-- Prove2me | solution 1 for CityKW.kw_nonDH_bound
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-04T22:27:00.054477+00:00
-- url     : https://prove2.me/submissions/613db277-32a1-4452-a49a-8ff2fb18362e

import Mathlib
import Definitions.hex_cd.hex_b3.Def_CityKW

open scoped ENNReal
open CityKW CryptologyCity

namespace KWCPPf

variable {G : Type*} [Group G] {g : G} {p : ℕ}

lemma gpow_add [NeZero p] (hg : orderOf g = p) (a b : ZMod p) :
    g ^ (a + b).val = g ^ a.val * g ^ b.val := by
  rw [← pow_add, ZMod.val_add]
  conv_rhs => rw [← pow_mod_orderOf, hg]

lemma gpow_mul [NeZero p] (hg : orderOf g = p) (a b : ZMod p) :
    (g ^ a.val) ^ b.val = g ^ (a * b).val := by
  rw [← pow_mul, ZMod.val_mul]
  conv_lhs => rw [← pow_mod_orderOf, hg]

lemma gpow_injective [NeZero p] (hg : orderOf g = p) :
    Function.Injective fun z : ZMod p => g ^ z.val := by
  intro a b hab
  apply ZMod.val_injective
  refine pow_injOn_Iio_orderOf ?_ ?_ hab <;> simp [Set.mem_Iio, hg, ZMod.val_lt]

lemma exists_gpow [NeZero p] (hg : IsCyclicGroupOfOrder g p) (h : G) :
    ∃ w : ZMod p, h = g ^ w.val := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg.generates h)
  refine ⟨(k : ZMod p), ?_⟩
  rw [← zpow_natCast, ZMod.val_intCast, ← zpow_mod_orderOf, hg.orderOf_eq]

lemma gpow_neg [NeZero p] (hg : orderOf g = p) (a : ZMod p) : g ^ (-a).val = (g ^ a.val)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← gpow_add hg, neg_add_cancel, ZMod.val_zero, pow_zero]

lemma map_uniform_of_bijective {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    {f : α → β} (hf : Function.Bijective f) :
    (PMF.uniformOfFintype α).map f = PMF.uniformOfFintype β := by
  classical
  let e := Equiv.ofBijective f hf
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · have hb : f (e.symm b) = b := e.apply_symm_apply b
    simp [PMF.uniformOfFintype_apply, Fintype.card_congr e, hb]
  · intro a ha
    have : b ≠ f a := fun h => ha (by rw [h]; exact (e.symm_apply_apply a).symm)
    simp [this]

lemma cp_ss [DecidableEq G] [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p) (h X Y u v : G)
    (e s e' s' : ZMod p)
    (h₁ : cpAccepts g h X Y u v e s = true) (h₂ : cpAccepts g h X Y u v e' s' = true)
    (hne : e ≠ e') :
    X = g ^ ((s - s') * (e - e')⁻¹).val ∧ Y = h ^ ((s - s') * (e - e')⁻¹).val := by
  have ho := hg.orderOf_eq
  obtain ⟨w, rfl⟩ := exists_gpow hg h
  obtain ⟨a, rfl⟩ := exists_gpow hg X
  obtain ⟨b, rfl⟩ := exists_gpow hg Y
  obtain ⟨c, rfl⟩ := exists_gpow hg u
  obtain ⟨d, rfl⟩ := exists_gpow hg v
  simp only [cpAccepts, decide_eq_true_eq, gpow_mul ho, ← gpow_add ho] at h₁ h₂ ⊢
  have e₁ := gpow_injective ho h₁.1
  have e₂ := gpow_injective ho h₂.1
  have f₁ := gpow_injective ho h₁.2
  have f₂ := gpow_injective ho h₂.2
  have hd : e - e' ≠ 0 := sub_ne_zero.2 hne
  have hd' : (e - e') * (e - e')⁻¹ = 1 := mul_inv_cancel₀ hd
  constructor
  · congr 2
    linear_combination (-(e - e')⁻¹) * (e₁ - e₂) - a * hd'
  · congr 2
    linear_combination (-(e - e')⁻¹) * (f₁ - f₂) - b * hd'

end KWCPPf

namespace KWCPPf

lemma pure_true (b : Bool) : (PMF.pure b) true = if b then 1 else 0 := by
  cases b <;> simp

lemma bind_le {α β : Type*} (q : PMF α) (f : α → PMF β) (b : β) (c : ℝ≥0∞)
    (h : ∀ a ∈ q.support, f a b ≤ c) : q.bind f b ≤ c := by
  rw [PMF.bind_apply]
  calc ∑' a, q a * f a b ≤ ∑' a, q a * c := by
        refine ENNReal.tsum_le_tsum fun a => ?_
        by_cases ha : q a = 0
        · simp [ha]
        · exact by gcongr; exact h a ((PMF.mem_support_iff q a).2 ha)
    _ = c := by rw [ENNReal.tsum_mul_right, q.tsum_coe, one_mul]

lemma bind_finset_eq_sum {α β : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → PMF β) (b : β) :
    (PMF.uniformOfFinset s hs).bind f b = ∑ a ∈ s, (s.card : ℝ≥0∞)⁻¹ * f a b := by
  classical
  rw [PMF.bind_apply, tsum_eq_sum (s := s)]
  · exact Finset.sum_congr rfl fun a ha => by rw [PMF.uniformOfFinset_apply_of_mem hs ha]
  · intro a ha; rw [PMF.uniformOfFinset_apply_of_notMem hs ha, zero_mul]

lemma sum_good_le {ι : Type*} (C : Finset ι) (good : ι → Prop) [DecidablePred good]
    (huniq : ∀ e e', good e → good e' → e = e') (f : ι → ℝ≥0∞)
    (hf : ∀ e, f e ≤ if good e then 1 else 0) :
    ∑ e ∈ C, (C.card : ℝ≥0∞)⁻¹ * f e ≤ (C.card : ℝ≥0∞)⁻¹ := by
  calc ∑ e ∈ C, (C.card : ℝ≥0∞)⁻¹ * f e
      ≤ ∑ e ∈ C, (C.card : ℝ≥0∞)⁻¹ * (if good e then 1 else 0) :=
        Finset.sum_le_sum fun e _ => by gcongr; exact hf e
    _ = (C.card : ℝ≥0∞)⁻¹ * ((C.filter good).card : ℝ≥0∞) := by
        rw [← Finset.mul_sum, Finset.sum_boole]
    _ ≤ (C.card : ℝ≥0∞)⁻¹ * 1 := by
        gcongr
        have : (C.filter good).card ≤ 1 := Finset.card_le_one.2 fun a ha b hb =>
          huniq a b (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
        exact_mod_cast this
    _ = _ := mul_one _

lemma good_unique {G : Type*} [Group G] [DecidableEq G] {g : G} {p : ℕ} [Fact p.Prime]
    (hg : IsCyclicGroupOfOrder g p) {h X Y : G} (hDH : ¬ IsDHTuple g h X Y p) (u w : G)
    (e e' : ZMod p) (h1 : ∃ s, cpAccepts g h X Y u w e s = true)
    (h2 : ∃ s, cpAccepts g h X Y u w e' s = true) : e = e' := by
  by_contra hne
  obtain ⟨s, hs⟩ := h1
  obtain ⟨s', hs'⟩ := h2
  obtain ⟨hx, hy⟩ := cp_ss hg h X Y u w e s e' s' hs hs' hne
  exact hDH ⟨_, hx, hy⟩

end KWCPPf

namespace KWCPPf

lemma lookup_mem {α β : Type*} [BEq α] [LawfulBEq α] (T : List (α × β)) (y : α) (e : β)
    (h : T.lookup y = some e) : (y, e) ∈ T := by
  induction T with
  | nil => simp at h
  | cons a T ih =>
    obtain ⟨k, b⟩ := a
    simp only [List.lookup] at h
    split at h
    · rename_i hk
      have : y = k := by simpa using hk
      subst this; cases h; simp
    · exact List.mem_cons_of_mem _ (ih h)

lemma sum_hash_le {ι : Type*} (C : Finset ι) (hC : C.Nonempty) (good : ι → Prop)
    [DecidablePred good] (huniq : ∀ e e', good e → good e' → e = e') (f : ι → ℝ≥0∞) (c : ℝ≥0∞)
    (hf : ∀ e, f e ≤ (if good e then 1 else 0) + c) :
    ∑ e ∈ C, (C.card : ℝ≥0∞)⁻¹ * f e ≤ (C.card : ℝ≥0∞)⁻¹ + c := by
  have hk : (C.card : ℝ≥0∞) * (C.card : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by exact_mod_cast hC.card_pos.ne') (ENNReal.natCast_ne_top _)
  calc ∑ e ∈ C, (C.card : ℝ≥0∞)⁻¹ * f e
      ≤ ∑ e ∈ C, ((C.card : ℝ≥0∞)⁻¹ * (if good e then 1 else 0) + (C.card : ℝ≥0∞)⁻¹ * c) :=
        Finset.sum_le_sum fun e _ => by rw [← mul_add]; gcongr; exact hf e
    _ = ∑ e ∈ C, (C.card : ℝ≥0∞)⁻¹ * (if good e then 1 else 0) +
          (C.card : ℝ≥0∞) * ((C.card : ℝ≥0∞)⁻¹ * c) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C.card : ℝ≥0∞)⁻¹ + c := by
        rw [← mul_assoc, hk, one_mul]
        gcongr
        exact sum_good_le C good huniq _ fun e => le_rfl

section KW

variable {G : Type*} [Group G] [DecidableEq G] {M : Type*} [DecidableEq M] {p : ℕ}

def Good (g h X Y : G) (y : G × G) (e : ZMod p) : Prop :=
  ∃ s, cpAccepts g h X Y y.1 y.2 e s = true

def Clean (g h X Y : G) (T : KWTable G M p) (Q : List M) : Prop :=
  ∀ ent ∈ T, ent.1.2 ∉ Q → ¬ Good g h X Y ent.1.1 ent.2

noncomputable def fin (g h X Y : G) (C : Finset (ZMod p)) (hC : C.Nonempty)
    (out : (M × G × G × ZMod p) × KWTable G M p × List M) : PMF Bool :=
  (kwRO C hC out.2.1 ((out.1.2.1, out.1.2.2.1), out.1.1)).map fun eT =>
    cpAccepts g h X Y out.1.2.1 out.1.2.2.1 eT.1 out.1.2.2.2 && !(out.2.2.contains out.1.1)

lemma fin_le [Fact p.Prime] (g : G) (hg : IsCyclicGroupOfOrder g p) (h X Y : G)
    (hDH : ¬ IsDHTuple g h X Y p) (C : Finset (ZMod p)) (hC : C.Nonempty)
    (m : M) (u w : G) (s : ZMod p) (T : KWTable G M p) (Q : List M) (hT : Clean g h X Y T Q) :
    fin g h X Y C hC ((m, u, w, s), T, Q) true ≤ (C.card : ℝ≥0∞)⁻¹ := by
  classical
  unfold fin kwRO
  dsimp only
  cases hl : T.lookup ((u, w), m) with
  | some e =>
    simp only [PMF.pure_map, pure_true]
    have : (cpAccepts g h X Y u w e s && !Q.contains m) = false := by
      by_cases hm : m ∈ Q
      · simp [hm]
      · have hmem := lookup_mem T _ _ hl
        have hng := hT _ hmem hm
        have : cpAccepts g h X Y u w e s = false := by
          simpa using fun h' => hng ⟨s, h'⟩
        simp [this]
    rw [this]; simp
  | none =>
    simp only
    rw [← PMF.bind_pure_comp, PMF.bind_map, bind_finset_eq_sum]
    refine sum_good_le C (fun e => Good g h X Y (u, w) e)
      (fun e e' h1 h2 => good_unique hg hDH u w e e' h1 h2) _ fun e => ?_
    simp only [Function.comp_apply, pure_true]
    split_ifs with h1 h2 <;> try simp
    exact h2 ⟨s, by simp only [Bool.and_eq_true] at h1; exact h1.1⟩

lemma main [Fact p.Prime] (g : G) (hg : IsCyclicGroupOfOrder g p) (h X Y : G)
    (hDH : ¬ IsDHTuple g h X Y p) (C : Finset (ZMod p)) (hC : C.Nonempty) :
    ∀ (P : KWProg G M p) (qH qS : ℕ), P.Within qH qS → ∀ (T : KWTable G M p) (Q : List M),
      Clean g h X Y T Q →
      ((P.runSim g h X Y p C hC T Q).bind (fin g h X Y C hC)) true ≤
        (qH : ℝ≥0∞) * (C.card : ℝ≥0∞)⁻¹ + (C.card : ℝ≥0∞)⁻¹ := by
  classical
  intro P
  induction P with
  | done m u w s =>
    intro qH qS _ T Q hT
    simp only [KWProg.runSim, PMF.pure_bind]
    exact (fin_le g hg h X Y hDH C hC m u w s T Q hT).trans le_add_self
  | hash u w m k ih =>
    intro qH qS hW T Q hT
    obtain ⟨hq, hk⟩ := hW
    have hb : ∀ e T', Clean g h X Y T' Q →
        ((k e).runSim g h X Y p C hC T' Q).bind (fin g h X Y C hC) true ≤
          (qH : ℝ≥0∞) * (C.card : ℝ≥0∞)⁻¹ := by
      intro e T' hT'
      refine (ih e (qH - 1) qS (hk e) T' Q hT').trans (le_of_eq ?_)
      conv_rhs => rw [← Nat.sub_add_cancel hq]
      push_cast; ring
    simp only [KWProg.runSim, PMF.bind_bind]
    unfold kwRO
    cases hl : T.lookup ((u, w), m) with
    | some e =>
      simp only [PMF.pure_bind]
      exact (hb e T hT).trans le_self_add
    | none =>
      simp only [PMF.bind_map]
      rw [bind_finset_eq_sum, add_comm]
      refine sum_hash_le C hC (fun e => Good g h X Y (u, w) e)
        (fun e e' h1 h2 => good_unique hg hDH u w e e' h1 h2) _ _ fun e => ?_
      simp only [Function.comp_apply]
      split_ifs with hgood
      · exact (PMF.coe_le_one _ _).trans le_self_add
      · refine (hb e _ ?_).trans le_add_self
        intro ent hent hnot
        rcases List.mem_cons.1 hent with rfl | hent
        · exact hgood
        · exact hT ent hent hnot
  | sign m k ih =>
    intro qH qS hW T Q hT
    obtain ⟨_, hk⟩ := hW
    simp only [KWProg.runSim, PMF.bind_bind]
    refine bind_le _ _ _ _ fun e _ => bind_le _ _ _ _ fun s _ => ?_
    refine ih _ qH (qS - 1) (hk _) _ _ ?_
    have hT' : Clean g h X Y T (m :: Q) := fun ent hent hnot =>
      hT ent hent fun hq => hnot (List.mem_cons_of_mem _ hq)
    split
    · exact hT'
    · intro ent hent hnot
      rcases List.mem_cons.1 hent with rfl | hent
      · exact absurd (List.mem_cons_self) hnot
      · exact hT' ent hent hnot

end KW

end KWCPPf

theorem solution {G : Type*} [Group G] [DecidableEq G] {M : Type*} [DecidableEq M]
    (g : G) (p : ℕ) [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p) (C : Finset (ZMod p))
    (hC : C.Nonempty) (qH qS : ℕ) (A : KWForger G M p)
    (hA : ∀ h X Y, ∀ P ∈ (A h X Y).support, P.Within qH qS) (h X Y : G)
    (hDH : ¬ IsDHTuple g h X Y p) :
    kwSimGame g p C hC A h X Y true ≤ ((qH + 1 : ℕ) : ℝ≥0∞) / C.card := by
  have hb := KWCPPf.bind_le (A h X Y) _ true
    ((qH : ℝ≥0∞) * (C.card : ℝ≥0∞)⁻¹ + (C.card : ℝ≥0∞)⁻¹) fun P hP =>
      KWCPPf.main g hg h X Y hDH C hC P qH qS (hA h X Y P hP) [] [] (by intro ent hent; simp at hent)
  refine le_of_le_of_eq hb ?_
  rw [div_eq_mul_inv]; push_cast; ring

