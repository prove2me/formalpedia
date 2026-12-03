-- Prove2me | solution 1 for WassMMSE.FW.lemma_6_3_i
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T22:41:01.176388+00:00
-- url     : https://prove2.me/submissions/2224b230-5f22-46ed-b8d4-5bc1190b89e8

import Definitions.hex_02.hex_2f.Def_WassMMSE_FW_Setting
open scoped RealInnerProductSpace
open WassMMSE.FW

private theorem fw_mem_segment {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) {x y : E} (hx : x ∈ S) (hy : y ∈ S)
    {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    x + a • (y - x) ∈ S := by
  have h := hS hx hy (sub_nonneg.mpr ha.2) ha.1 (sub_add_cancel (1 : ℝ) a)
  convert h using 1
  rw [sub_smul, one_smul, smul_sub]
  abel

private theorem fw_tangent {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {S : Set E} {f : E → ℝ} (hf : IsConvexDiffObjective S f)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    ⟪y - x, gradient f x⟫ ≤ f y - f x := by
  let z : ℝ → E := fun a => x + a • (y - x)
  let g : ℝ → ℝ := fun a => f (z a)
  have hz (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) : z a ∈ S :=
    fw_mem_segment hf.1.1 hx hy ha
  have hgc : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro a ha b hb u v hu hv huv
    have he : z (u • a + v • b) = u • z a + v • z b := by
      dsimp [z]
      rw [smul_add, smul_add]
      change x + (u*a + v*b) • (y-x) = _
      rw [add_smul, mul_smul, mul_smul]
      have hxx : x = u • x + v • x := by rw [← add_smul, huv, one_smul]
      calc
        x + (u • a • (y-x) + v • b • (y-x)) =
            (u • x + v • x) + (u • a • (y-x) + v • b • (y-x)) :=
          congrArg (fun w => w + (u • a • (y-x) + v • b • (y-x))) hxx
        _ = _ := by abel
    change f (z (u • a + v • b)) ≤ u • f (z a) + v • f (z b)
    rw [he]
    exact hf.1.2 (hz a ha) (hz b hb) hu hv huv
  have hz0 : z 0 = x := by simp [z]
  have hz1 : z 1 = y := by simp [z]
  have hline : HasDerivAt z (y-x) 0 := by
    simpa [z] using ((hasDerivAt_id (0 : ℝ)).smul_const (y-x)).const_add x
  have hfd := (hf.2 x hx).hasGradientAt.hasFDerivAt
  rw [← hz0] at hfd
  have hgd : HasDerivAt g ⟪y-x,gradient f x⟫ 0 := by
    have hcomp := hfd.comp_hasDerivAt (0 : ℝ) hline
    rw [hz0] at hcomp
    change HasDerivAt g ⟪gradient f x, y-x⟫ 0 at hcomp
    rwa [real_inner_comm] at hcomp
  have h := hgc.le_slope_of_hasDerivAt (show (0 : ℝ) ∈ Set.Icc 0 1 by simp)
    (show (1 : ℝ) ∈ Set.Icc 0 1 by simp) zero_lt_one hgd
  simpa [slope, g, hz0, hz1] using h
theorem solution
    {K : ℕ} {d : Fin K → ℕ} {S : Set (BlockSpace K d)}
    {Sk : (k : Fin K) → Set (EuclideanSpace ℝ (Fin (d k)))}
    {f : BlockSpace K d → ℝ} {F : BlockSpace K d → BlockSpace K d} {δ : ℝ}
    (hS : IsBlockFeasibleSet S Sk) (hf : IsConvexDiffObjective S f)
    (hF : IsInexactOracle S f F δ)
    {fstar : ℝ} (hfstar : IsLeast (f '' S) fstar) {s : BlockSpace K d} (hs : s ∈ S) :
    δ * (f s - fstar) ≤ fwGap f F s := by
  obtain ⟨y, hy, hyval⟩ := hfstar.1
  have htan := fw_tangent hf hs hy
  rw [hyval] at htan
  have hor := (hF.2.2 s hs).2 y hy
  have hscaled := mul_le_mul_of_nonneg_left htan hF.1
  unfold fwGap fwDirection
  linarith only [hscaled, hor]

#print axioms solution
