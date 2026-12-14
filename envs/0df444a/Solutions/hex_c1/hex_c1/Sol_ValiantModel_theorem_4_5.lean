-- Prove2me | solution 1 for ValiantModel.theorem_4_5
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:18:06.24708+00:00
-- url     : https://prove2.me/submissions/2b4c69a7-943d-4860-9243-1adb09d53935

import Mathlib
import Definitions.hex_63.hex_b5.Def_ValiantModel_HasUniformSuccess

open ValiantModel MeasureTheory

private lemma failure_bound_iff {α : Type} (P : PMF α) (E : Set α) {δ : ℝ} (hδ : 0 ≤ δ) :
    ENNReal.ofReal (1 - δ) ≤ P.toOuterMeasure E ↔
      P.toOuterMeasure Eᶜ ≤ ENNReal.ofReal δ := by
  let : MeasurableSpace α := ⊤
  have hm : MeasurableSet E := trivial
  rw [← P.toMeasure_apply_eq_toOuterMeasure_apply hm,
    ← P.toMeasure_apply_eq_toOuterMeasure_apply hm.compl, prob_compl_eq_one_sub hm,
    ENNReal.ofReal_sub 1 hδ, ENNReal.ofReal_one]
  exact tsub_le_iff_tsub_le

private lemma no_mass {α : Type} (P : PMF α) (E : Set α) (he : ∀ o ∈ E, False) :
    P.toOuterMeasure E = 0 := by
  rw [Set.eq_empty_of_forall_notMem he, measure_empty]

private lemma conditioned_spec {d : ℕ} (D : PMF (Point d)) (h : Hypothesis d)
    (ν : PMF (Point d)) (hν : Compatible ν h) :
    Compatible (conditioned D h ν) h ∧ ∀ x, h x = true → D x ≤ conditioned D h ν x := by
  unfold conditioned
  split
  · rename_i hne
    refine ⟨fun x hx => ((PMF.mem_support_filter_iff hne).mp hx).1, ?_⟩
    intro x hx
    rw [PMF.filter_apply, Set.indicator_of_mem (show x ∈ supp h from hx)]
    apply le_mul_of_one_le_right'
    apply ENNReal.one_le_inv.mpr
    refine le_trans ?_ D.tsum_coe.le
    exact ENNReal.tsum_le_tsum fun _ => Set.indicator_apply_le fun _ => le_rfl
  · rename_i hne
    refine ⟨hν, fun x hx => ?_⟩
    rw [(D.apply_eq_zero_iff x).mpr (fun hxD => hne ⟨x, hx, hxD⟩)]
    exact bot_le

-- For an event requiring consistency with h, switching both oracles to h and Dh
-- can only increase its probability, even when the protocol is adaptive.
private lemma run_consistent_le {d : ℕ} (hstar h : Hypothesis d) (D Dh : PMF (Point d))
    (hD : ∀ x, h x = true → D x ≤ Dh x) (p : Protocol d) (E : Set (Outcome d))
    (hE : ∀ o ∈ E, (∀ x ∈ o.examples, h x = true) ∧
      (∀ t ∈ o.transcript, h t.1 = t.2)) :
    (p.run hstar D).toOuterMeasure E ≤ (p.run h Dh).toOuterMeasure E := by
  induction p generalizing E with
  | output g => simp only [Protocol.run, le_refl]
  | «example» k ih =>
    simp only [Protocol.run, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply]
    apply ENNReal.tsum_le_tsum
    intro x
    by_cases hx : h x = true
    · refine mul_le_mul' (hD x hx) (ih x _ ?_)
      intro o ho
      have hc := hE ⟨x :: o.examples, o.transcript, o.output⟩ ho
      exact ⟨fun y hy => hc.1 y (List.mem_cons_of_mem x hy), hc.2⟩
    · rw [no_mass, mul_zero]
      · exact bot_le
      · intro o ho
        exact hx ((hE ⟨x :: o.examples, o.transcript, o.output⟩ ho).1 x List.mem_cons_self)
  | query x k ih =>
    simp only [Protocol.run, PMF.toOuterMeasure_map_apply]
    by_cases hx : h x = hstar x
    · rw [hx]
      apply ih
      intro o ho
      have hc := hE ⟨o.examples, (x, hstar x) :: o.transcript, o.output⟩ ho
      exact ⟨hc.1, fun t ht => hc.2 t (List.mem_cons_of_mem _ ht)⟩
    · rw [no_mass]
      · exact bot_le
      · intro o ho
        exact hx ((hE ⟨o.examples, (x, hstar x) :: o.transcript, o.output⟩ ho).2
          (x, hstar x) List.mem_cons_self)

private lemma uniform_of_guarantee {d : ℕ} (Hd : Set (Hypothesis d)) (P : PMF (Protocol d))
    (ε δ : ℝ) (hδ : 0 < δ) (hn : 0 < (Hd.ncard : ℝ))
    (hg : Guarantee Hd P ε (δ / Hd.ncard)) : UniformGuarantee Hd P ε δ := by
  classical
  intro hstar _ D _ ν hν
  let bad (a : Hd) : Set (Outcome d) :=
    {o | a.val ∈ positiveVS Hd o.examples.toFinset ∩ transcriptVS Hd o.transcript ∧
      (supp a.val).Nonempty ∧ ¬ MeetsValiant a.val (conditioned D a.val (ν a.val)) ε o.output}
  have hbad (a : Hd) :
      (runLaw P hstar D).toOuterMeasure (bad a) ≤ ENNReal.ofReal (δ / Hd.ncard) := by
    by_cases hs : (supp a.val).Nonempty
    · let Dh := conditioned D a.val (ν a.val)
      obtain ⟨hcomp, hdom⟩ := conditioned_spec D a.val (ν a.val) (hν a.val hs)
      calc
        _ ≤ (runLaw P a.val Dh).toOuterMeasure (bad a) := by
          simp only [runLaw, PMF.toOuterMeasure_bind_apply]
          apply ENNReal.tsum_le_tsum
          intro p
          refine mul_le_mul' le_rfl (run_consistent_le hstar a.val D Dh hdom p _ ?_)
          intro o ho
          exact ⟨fun x hx => ho.1.1.2 x (List.mem_toFinset.mpr hx), ho.1.2.2⟩
        _ ≤ (runLaw P a.val Dh).toOuterMeasure {o | MeetsValiant a.val Dh ε o.output}ᶜ :=
          measure_mono (fun _ ho => ho.2.2)
        _ ≤ _ := (failure_bound_iff _ _ (div_pos hδ hn).le).mp (hg a.val a.property Dh hcomp)
    · rw [no_mass]
      · exact bot_le
      · exact fun _ ho => hs ho.2.1
  apply (failure_bound_iff _ _ hδ.le).mpr
  calc
    _ ≤ (runLaw P hstar D).toOuterMeasure (⋃ a : Hd, bad a) := by
      apply measure_mono
      intro o ho
      by_contra hout
      apply ho
      intro h hmem hs
      by_contra hfail
      exact hout (Set.mem_iUnion.mpr ⟨⟨h, hmem.1.1⟩, hmem, hs, hfail⟩)
    _ ≤ ∑ a : Hd, (runLaw P hstar D).toOuterMeasure (bad a) :=
      measure_iUnion_fintype_le _ bad
    _ ≤ ∑ _a : Hd, ENNReal.ofReal (δ / Hd.ncard) := Finset.sum_le_sum fun a _ => hbad a
    _ = ENNReal.ofReal δ := by
      rw [Finset.sum_const, Finset.card_univ, Set.fintypeCard_eq_ncard, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hn.le, mul_div_cancel₀ _ hn.ne']

theorem solution (H : ConceptSequence) (L : Learner) (m : ℕ → ℝ → ℝ → ℕ)
    (hL : HasComplexity H L m) :
    ∃ L' : Learner, HasUniformSuccess H L' fun d ε δ => m d ε (δ / ((H d).ncard : ℝ)) := by
  classical
  refine ⟨fun d ε δ => if (H d).Nonempty then L d ε (δ / (H d).ncard)
    else PMF.pure (Protocol.output (fun _ => false)), ?_⟩
  intro d hd ε δ hε hε' hδ hδ'
  by_cases hne : (H d).Nonempty
  · simp only [if_pos hne]
    have hnat : 0 < (H d).ncard := hne.ncard_pos
    have h1 : 1 ≤ ((H d).ncard : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hnat
    have hn : 0 < ((H d).ncard : ℝ) := zero_lt_one.trans_le h1
    obtain ⟨hb, hg⟩ := hL d hd ε _ hε hε' (div_pos hδ hn) ((div_le_self hδ.le h1).trans_lt hδ')
    exact ⟨hb, uniform_of_guarantee _ _ _ _ hδ hn hg⟩
  · simp only [if_neg hne]
    constructor
    · intro p hp
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hp
      subst p
      simp [Protocol.exampleDepth, Protocol.queryDepth]
    · intro h hh
      exact (hne ⟨h, hh⟩).elim
