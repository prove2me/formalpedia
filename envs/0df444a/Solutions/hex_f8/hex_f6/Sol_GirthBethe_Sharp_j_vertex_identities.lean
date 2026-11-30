-- Prove2me | solution 1 for GirthBethe.Sharp.j_vertex_identities
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:12:59.97531+00:00
-- url     : https://prove2.me/submissions/8419bee4-411a-4b12-be16-078d47fbb16d

import Mathlib
import Definitions.hex_93.hex_6b.Def_GirthBethe_Sharp_MatchingLaw

open Finset GirthBethe.Sharp

namespace GBx_INF1J

open scoped Classical

lemma sfc {α : Type*} {s : Finset α} {p q : α → Prop} {dp : DecidablePred p} {dq : DecidablePred q}
    (H : ∀ x, p x ↔ q x) (f : α → ℝ) :
    @Finset.sum _ _ _ (@Finset.filter _ p dp s) f = @Finset.sum _ _ _ (@Finset.filter _ q dq s) f := by
  rw [sum_filter, sum_filter]; refine sum_congr rfl fun x _ => ?_
  by_cases h : p x
  · rw [if_pos h, if_pos ((H x).1 h)]
  · rw [if_neg h, if_neg (fun h' => h ((H x).2 h'))]

noncomputable def joint2 {Ω α β : Type*} [Fintype Ω] (P : Ω → ℝ) (U : Ω → α) (Y : Ω → β)
    (a : α) (y : β) : ℝ :=
  ∑ ω with U ω = a ∧ Y ω = y, P ω

lemma joint2_comm {Ω α β : Type*} [Fintype Ω] (P : Ω → ℝ) (U : Ω → α) (Y : Ω → β)
    (a : α) (y : β) : joint2 P U Y a y = joint2 P Y U y a := by
  unfold joint2; exact sfc (fun _ => and_comm) _

lemma condLaw_eq {Ω α β : Type*} [Fintype Ω] (P : Ω → ℝ) (U : Ω → α) (Y : Ω → β)
    (y : β) (a : α) (h : law P Y y ≠ 0) : condLaw P U Y y a = joint2 P U Y a y / law P Y y := by
  unfold condLaw; rw [if_neg h]; rfl

variable {Ω β : Type*} [Fintype Ω] [Fintype β]

noncomputable def joint (μ : Ω → ℝ) (X : Ω → β) (B : Ω → Bool) (b0 : Bool) (w : β) : ℝ :=
  joint2 μ X B w b0

lemma joint_nonneg (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (X : Ω → β) (B : Ω → Bool) (b0 : Bool)
    (w : β) : 0 ≤ joint μ X B b0 w := by unfold joint joint2; exact sum_nonneg (fun ω _ => hμ ω)

lemma joint_le (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (X : Ω → β) (B : Ω → Bool) (b0 : Bool)
    (w : β) : joint μ X B b0 w ≤ law μ X w := by
  unfold joint joint2 law
  rw [sum_filter, sum_filter]
  refine sum_le_sum fun ω _ => ?_
  by_cases h1 : X ω = w
  · by_cases h2 : B ω = b0
    · rw [if_pos ⟨h1, h2⟩, if_pos h1]
    · rw [if_neg (fun h => h2 h.2), if_pos h1]; exact hμ ω
  · rw [if_neg (fun h => h1 h.1), if_neg h1]

lemma joint_add (μ : Ω → ℝ) (X : Ω → β) (B : Ω → Bool) (w : β) :
    joint μ X B true w + joint μ X B false w = law μ X w := by
  unfold joint joint2 law
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun ω _ => ?_
  by_cases h1 : X ω = w
  · cases hb : B ω <;> simp [h1]
  · simp [h1]

lemma sum_joint (μ : Ω → ℝ) (X : Ω → β) (B : Ω → Bool) (b0 : Bool) :
    ∑ w, joint μ X B b0 w = law μ B b0 := by
  unfold joint joint2 law
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  by_cases hb : B ω = b0
  · simp [hb]
  · simp [hb]

lemma sum_law (μ : Ω → ℝ) (X : Ω → β) : ∑ w, law μ X w = ∑ ω, μ ω := by
  unfold law
  simp only [sum_filter]
  rw [sum_comm]
  simp

lemma law_bool (μ : Ω → ℝ) (B : Ω → Bool) : law μ B true + law μ B false = ∑ ω, μ ω := by
  rw [← sum_law μ B]
  simp

lemma gibbs_term (s P : ℝ) (hs : 0 ≤ s) (hP : 0 ≤ P) (h : 0 < s → 0 < P) :
    s - P ≤ s * Real.log (s / P) := by
  rcases hs.eq_or_lt with h0 | hpos
  · subst h0; simp; linarith
  · have hP' := h hpos
    have h1 := Real.log_le_sub_one_of_pos (div_pos hP' hpos)
    rw [Real.log_div hP'.ne' hpos.ne'] at h1
    rw [Real.log_div hpos.ne' hP'.ne']
    have h2 : s * (P / s) = P := by field_simp
    nlinarith

lemma kl_bayes (μ : Ω → ℝ) (hμ : μ ∈ stdSimplex ℝ Ω) (X : Ω → β) (B : Ω → Bool) (b0 : Bool) :
    (if law μ B b0 = 0 then 0 else law μ B b0 * (klDiv (condLaw μ X B b0) (law μ X)).toReal) =
      Real.negMulLog (law μ B b0) +
        ∑ w, joint μ X B b0 w * Real.log (joint μ X B b0 w / law μ X w) := by
  have hnn : ∀ ω, 0 ≤ μ ω := hμ.1
  have hJ0 := joint_nonneg μ hnn X B b0
  have hJP := joint_le μ hnn X B b0
  have hsumJ := sum_joint μ X B b0
  have hsumP : ∑ w, law μ X w = 1 := (sum_law μ X).trans hμ.2
  split_ifs with hc
  · have h0 : ∀ w, joint μ X B b0 w = 0 := fun w =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => hJ0 w)).1 (hsumJ.trans hc) w (mem_univ _)
    simp [h0, hc]
  · set c := law μ B b0 with hcdef
    have hcpos : 0 < c := lt_of_le_of_ne (hsumJ ▸ sum_nonneg fun w _ => hJ0 w) (Ne.symm hc)
    have hcond : condLaw μ X B b0 = fun w => joint μ X B b0 w / c := by
      funext w; rw [condLaw_eq _ _ _ _ _ hc]; rfl
    set S : β → ℝ := fun w => joint μ X B b0 w / c with hS
    have hSpos : ∀ w, 0 < S w → 0 < law μ X w := fun w h => by
      have : 0 < joint μ X B b0 w := by
        rcases (hJ0 w).eq_or_lt with h' | h'
        · simp [hS, ← h'] at h
        · exact h'
      exact lt_of_lt_of_le this (hJP w)
    have hgibbs : 0 ≤ ∑ w, S w * Real.log (S w / law μ X w) := by
      have hsumS : ∑ w, S w = 1 := by
        simp only [hS, ← sum_div, hsumJ]; exact div_self hc
      have := sum_le_sum fun w (_ : w ∈ univ) =>
        gibbs_term (S w) (law μ X w) (div_nonneg (hJ0 w) hcpos.le)
          (le_trans (hJ0 w) (hJP w)) (hSpos w)
      rw [sum_sub_distrib, hsumS, hsumP, sub_self] at this
      exact this
    have hkl : (klDiv S (law μ X)).toReal = ∑ w, S w * Real.log (S w / law μ X w) := by
      unfold klDiv RobustKellyTV.kl
      rw [if_neg]
      · rw [EReal.toReal_coe_ennreal, ENNReal.toReal_ofReal]
        · exact Equiv.sum_comp (Fintype.equivFin β).symm (fun w => S w * Real.log (S w / law μ X w))
        · rw [Equiv.sum_comp (Fintype.equivFin β).symm (fun w => S w * Real.log (S w / law μ X w))]
          exact hgibbs
      · rintro ⟨i, hi1, hi2⟩
        have := hSpos _ hi1
        simp only at hi2
        linarith
    rw [hcond, hkl, mul_sum]
    have hterm : ∀ w, c * (S w * Real.log (S w / law μ X w)) =
        joint μ X B b0 w * Real.log (joint μ X B b0 w / law μ X w) -
          joint μ X B b0 w * Real.log c := by
      intro w
      rcases (hJ0 w).eq_or_lt with h' | h'
      · simp [hS, ← h']
      · have hP := lt_of_lt_of_le h' (hJP w)
        simp only [hS]
        rw [show joint μ X B b0 w / c / law μ X w = (joint μ X B b0 w / law μ X w) / c by
          rw [div_div, div_div, mul_comm]]
        rw [Real.log_div (div_pos h' hP).ne' hcpos.ne']
        field_simp
    rw [sum_congr rfl (fun w _ => hterm w), sum_sub_distrib, ← sum_mul, hsumJ, Real.negMulLog]
    ring

end GBx_INF1J

open GBx_INF1J in
open scoped Classical in
theorem solution {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (E : Finset (L × R)) (μ : PerfMatching E → ℝ) (hμ : μ ∈ stdSimplex ℝ (PerfMatching E))
    (star : L) (v : L ⊕ R) :
    jPlusV μ star v = shannon (localVec (edgeMarg μ) v) -
        ∑ w, law μ (matchX star) w * shannon (localVec (condMarg μ star w) v) ∧
      jMinusV μ star v = compEntropy (localVec (edgeMarg μ) v) -
        ∑ w, law μ (matchX star) w * compEntropy (localVec (condMarg μ star w) v) := by
  have hnn : ∀ σ, 0 ≤ μ σ := hμ.1
  have hbool : ∀ e : Edge E, law μ (edgeInd e) false = 1 - edgeMarg μ e := fun e => by
    have := law_bool μ (edgeInd e); rw [hμ.2] at this
    simp only [edgeMarg]; linarith
  -- per (e, w) identities
  have hT : ∀ (e : Edge E) (w : R), law μ (matchX star) w * Real.negMulLog (condMarg μ star w e) =
      -(joint μ (matchX star) (edgeInd e) true w *
        Real.log (joint μ (matchX star) (edgeInd e) true w / law μ (matchX star) w)) := by
    intro e w
    have hJ0 := joint_nonneg μ hnn (matchX star) (edgeInd e) true w
    have hJP := joint_le μ hnn (matchX star) (edgeInd e) true w
    by_cases hP : law μ (matchX star) w = 0
    · have : joint μ (matchX star) (edgeInd e) true w = 0 := le_antisymm (hP ▸ hJP) hJ0
      simp [hP, this]
    · simp only [condMarg]
      rw [condLaw_eq _ _ _ _ _ hP, joint2_comm, Real.negMulLog]
      change law μ (matchX star) w * (-(joint μ (matchX star) (edgeInd e) true w / law μ (matchX star) w) *
        Real.log (joint μ (matchX star) (edgeInd e) true w / law μ (matchX star) w)) = _
      field_simp
  have hTc : ∀ (e : Edge E) (w : R), law μ (matchX star) w *
      -((1 - condMarg μ star w e) * Real.log (1 - condMarg μ star w e)) =
      -(joint μ (matchX star) (edgeInd e) false w *
        Real.log (joint μ (matchX star) (edgeInd e) false w / law μ (matchX star) w)) := by
    intro e w
    have hJ0 := joint_nonneg μ hnn (matchX star) (edgeInd e) false w
    have hJt := joint_nonneg μ hnn (matchX star) (edgeInd e) true w
    have hadd := joint_add μ (matchX star) (edgeInd e) w
    by_cases hP : law μ (matchX star) w = 0
    · have : joint μ (matchX star) (edgeInd e) false w = 0 := by linarith
      simp [hP, this]
    · simp only [condMarg]
      rw [condLaw_eq _ _ _ _ _ hP, joint2_comm]
      change law μ (matchX star) w * -((1 - joint μ (matchX star) (edgeInd e) true w / law μ (matchX star) w) *
        Real.log (1 - joint μ (matchX star) (edgeInd e) true w / law μ (matchX star) w)) = _
      have h1 : 1 - joint μ (matchX star) (edgeInd e) true w / law μ (matchX star) w =
          joint μ (matchX star) (edgeInd e) false w / law μ (matchX star) w := by
        field_simp; linarith
      rw [h1]
      field_simp
  constructor
  · have hJ : ∀ e : Edge E, jPlus μ star e = Real.negMulLog (edgeMarg μ e) +
        ∑ w, joint μ (matchX star) (edgeInd e) true w *
          Real.log (joint μ (matchX star) (edgeInd e) true w / law μ (matchX star) w) :=
      fun e => kl_bayes μ hμ (matchX star) (edgeInd e) true
    simp only [jPlusV, vertexWeight, shannon, FuchsThesis.Types.entropy, localVec, mul_sum]
    rw [sum_comm (s := univ) (t := univ)]
    simp only [hT, hJ, sum_neg_distrib, sum_add_distrib]
    ring
  · have hJ : ∀ e : Edge E, jMinus μ star e = Real.negMulLog (1 - edgeMarg μ e) +
        ∑ w, joint μ (matchX star) (edgeInd e) false w *
          Real.log (joint μ (matchX star) (edgeInd e) false w / law μ (matchX star) w) := by
      intro e
      have := kl_bayes μ hμ (matchX star) (edgeInd e) false
      rw [hbool e] at this
      rw [← this]
      unfold jMinus
      by_cases h : edgeMarg μ e = 1
      · simp [h]
      · rw [if_neg h, if_neg (sub_ne_zero.mpr (Ne.symm h))]
    simp only [jMinusV, vertexWeight, compEntropy, localVec, mul_sum]
    rw [sum_comm (s := univ) (t := univ)]
    simp only [hTc, hJ, sum_neg_distrib, sum_add_distrib, Real.negMulLog, neg_mul]
    ring
