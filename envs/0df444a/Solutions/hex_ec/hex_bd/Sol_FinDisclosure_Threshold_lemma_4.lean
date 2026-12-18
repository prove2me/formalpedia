-- Prove2me | solution 1 for FinDisclosure.Threshold.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-18T10:02:45.010307+00:00
-- url     : https://prove2.me/submissions/b7d0a458-4ada-48a0-a09a-343b86a11092

import Definitions.hex_cc.hex_ba.Def_FinDisclosure_Threshold_Model

open Set

theorem solution (c f0 : ℝ → ℝ) (I B lam : ℝ) (hS : FinDisclosure.Threshold.Standing c f0 I B lam)
    (κ : ℝ) (hκ : 0 ≤ κ) :
    {s ∈ Icc (0:ℝ) 1 | 0 ≤ FinDisclosure.Threshold.gE c I B lam s + κ * (c s - I)} = ∅ ∨
      ∃ shat ∈ Icc (0:ℝ) 1,
        {s ∈ Icc (0:ℝ) 1 | 0 ≤ FinDisclosure.Threshold.gE c I B lam s + κ * (c s - I)} =
          Icc shat 1 := by
  let F (s : ℝ) := FinDisclosure.Threshold.gE c I B lam s + κ * (c s - I)
  let J := Icc (0:ℝ) 1
  let S := {s ∈ J | 0 ≤ F s}
  have hcont : ContinuousOn F J := by
    unfold F FinDisclosure.Threshold.gE
    exact ((((continuousOn_id.sub hS.c_cont).add continuousOn_const).add
      (continuousOn_const.mul (hS.c_cont.sub continuousOn_const))).add
      (continuousOn_const.mul (hS.c_cont.sub continuousOn_const)))
  have hmono : MonotoneOn F J := by
    intro x hx y hy hxy
    have hres := hS.resid_mono hx hy hxy
    have hcost := hS.c_mono hx hy hxy
    have h₁ := mul_le_mul_of_nonneg_left (sub_le_sub_right hcost I) hS.lam_nonneg
    have h₂ := mul_le_mul_of_nonneg_left (sub_le_sub_right hcost I) hκ
    unfold F FinDisclosure.Threshold.gE
    linarith
  have hc : IsCompact S := by
    change IsCompact (J ∩ F ⁻¹' Ici 0)
    exact hcont.upperSemicontinuousOn.isCompact_inter_preimage_Ici isCompact_Icc 0
  change S = ∅ ∨ ∃ shat ∈ J, S = Icc shat 1
  by_cases hne : S.Nonempty
  · obtain ⟨shat, hshat, hmin⟩ := hc.exists_isLeast hne
    refine Or.inr ⟨shat,hshat.1,?_⟩
    ext t
    constructor
    · intro ht
      exact ⟨hmin ht, ht.1.2⟩
    · intro ht
      have hj : t ∈ J := ⟨hshat.1.1.trans ht.1,ht.2⟩
      exact ⟨hj,hshat.2.trans (hmono hshat.1 hj ht.1)⟩
  · exact Or.inl (not_nonempty_iff_eq_empty.mp hne)
