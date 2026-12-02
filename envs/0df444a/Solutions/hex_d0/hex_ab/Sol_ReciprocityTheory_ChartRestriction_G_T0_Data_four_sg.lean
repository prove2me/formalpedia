-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.T0.Data.four_sg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T10:35:44.789565+00:00
-- url     : https://prove2.me/submissions/41cfa360-165b-4f7b-8340-a68b27d1b27a

import Definitions.hex_ec.hex_17.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HHINDD
import Definitions.hex_df.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_IntNsg
import Definitions.hex_a9.hex_83.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_LogHeightGeneratorLowerBound
import Definitions.hex_d9.hex_b5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_IntegralLeOfAeLeAffine
import Definitions.hex_82.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_LogNormNonneg
import Definitions.hex_89.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HHINDE
import Theorems.hex_c9.hex_7a.Thm_BlockPoly_translEquiv_apply
import Theorems.hex_79.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_int_neg
import Theorems.hex_59.hex_a6.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_integral_le_of_ae_le_affine
import Theorems.hex_97.hex_9e.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_norm_at_sg
import Theorems.hex_45.hex_4b.Thm_ReciprocityTheory_ChartRestriction_G_T0_GaussGen_translSEquiv_apply
import Theorems.hex_c5.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_gpt_succ
import Theorems.hex_0a.hex_59.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_gpt_zero
import Theorems.hex_b2.hex_1f.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_hImg_succ
import Theorems.hex_94.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_hImg_zero
import Theorems.hex_3f.hex_a8.Thm_ReciprocityTheory_MultiplicativeHeights_blockSphereMeasure_isProbability
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] BlockPoly.translEquiv_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.GaussGen.translSEquiv_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.gpt_succ
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.gpt_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.hImg_succ
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.hImg_zero



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.T0
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights MeasureTheory IsDedekindDomain
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
  {Ω : ι → Type} [∀ c, Field (Ω c)] [∀ c, Algebra K (Ω c)]
  {WT : Type} [AddCommGroup WT]
  {A : ι → Type} [∀ c, CommRing (A c)] [∀ c, Algebra (Ω c) (A c)] [∀ c, Algebra K (A c)]
  [∀ c, Algebra (𝓞 K) (A c)]
  {𝒜 : (c : ι) → WT → Submodule (Ω c) (A c)}
open ReciprocityTheory.ChartRestriction.G.T0.Data
variable (d : Data K ι Ω WT A)
namespace ReciprocityTheory.ChartRestriction.G.T0.Data
theorem _root_.solution (hd : d.AxH 𝒜) (h : d.S1) (G : WT) (ta : ∀ c, A c)
    (hta : ∀ c, ta c ∈ 𝒜 c G ∧ ta c ≠ 0) (sg : K →+* ℂ)
    (hbdd : BddAbove (Set.range fun p : (Σ c, PT (Ω := Ω c) sg) => d.nrm p.1 G (ta p.1) p.2))
    (c : ι) (hint : Integrable (fun z : BlockSphere d.D (d.N + 1) =>
        ∑ᶠ (P : Ω c →+* ℂ) (_ : P ∈ d.ST c sg (fun i j => spherePoint (z i) j)),
          Real.log (d.nrm c G (ta c) P)) (blockSphereProb d.D (d.N + 1))) :
    -((d.delc c : ℝ) * Real.log (d.supN sg G ta)) ≤
      ∫ z, (∑ᶠ (P : Ω c →+* ℂ) (_ : P ∈ d.ST c sg (fun i j => spherePoint (z i) j)),
        -Real.log (d.nrm c G (ta c) P)) ∂(blockSphereProb d.D (d.N + 1)) := by
  have := blockSphereMeasure_isProbability (B := d.D) (Nat.succ_pos d.N)
  have I2 := d.int_neg c sg (fun P => Real.log (d.nrm c G (ta c) P)) hint
  have k := integral_le_of_ae_le_affine (blockSphereProb d.D (d.N + 1)) (fun _ => (0 : ℝ)) _ _
    ((d.delc c : ℝ) * Real.log (d.supN sg G ta)) 0 (integrable_const 0) I2 I2 ?_
  · simp only [integral_zero, zero_mul, add_zero] at k
    linarith
  filter_upwards [d.norm_at_sg hd h c sg] with z hz
  obtain ⟨hfin0, hcard0, -, -⟩ := hz
  have hfin : (d.ST c sg (fun i j => spherePoint (z i) j)).Finite := hfin0
  have hcard : (d.ST c sg (fun i j => spherePoint (z i) j)).ncard = d.delc c := hcard0
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  rw [Set.ncard_eq_toFinset_card _ hfin] at hcard
  have e : (d.delc c : ℝ) * Real.log (d.supN sg G ta) =
      ∑ P ∈ hfin.toFinset, Real.log (d.supN sg G ta) := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
  rw [e, zero_mul, add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun P hP => ?_
  rw [Set.Finite.mem_toFinset] at hP
  have hn := hd.nrm_pos c P (hta c).1 (hta c).2
  have hle : d.nrm c G (ta c) P ≤ d.supN sg G ta :=
    le_ciSup (f := fun p : (Σ c, PT (Ω := Ω c) sg) => d.nrm p.1 G (ta p.1) p.2) hbdd ⟨c, ⟨P, hP.1⟩⟩
  have := Real.log_le_log hn hle
  linarith
end ReciprocityTheory.ChartRestriction.G.T0.Data
