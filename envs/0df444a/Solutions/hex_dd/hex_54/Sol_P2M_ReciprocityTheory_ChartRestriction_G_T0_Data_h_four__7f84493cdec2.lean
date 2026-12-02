-- Prove2me | solution 1 for P2M_ReciprocityTheory_ChartRestriction_G_T0_Data_h_four__7f84493cdec2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:37:53.548827+00:00
-- url     : https://prove2.me/submissions/6cf74067-64be-4868-a867-db36a30212bb

import Definitions.hex_ec.hex_17.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HHINDD
import Definitions.hex_df.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_IntNsg
import Definitions.hex_a9.hex_83.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_LogHeightGeneratorLowerBound
import Definitions.hex_d9.hex_b5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_IntegralLeOfAeLeAffine
import Definitions.hex_82.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_LogNormNonneg
import Definitions.hex_89.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HHINDE
import Theorems.hex_d0.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_four_sg
import Theorems.hex_39.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_sum_mult_logHeight_lower
import Theorems.hex_23.hex_b1.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_admissible_over_prime
import Theorems.hex_53.hex_73.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_logNorm_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
    (hta : ∀ c, ta c ∈ 𝒜 c G ∧ ta c ≠ 0)
    (hord : ∀ c (v : AddValuation (Ω c) (WithTop ℤ)), d.admitted c v → 0 ≤ d.ord c v G (ta c))
    (hbdd : ∀ sg : K →+* ℂ, BddAbove (Set.range fun p : (Σ c, PT (Ω := Ω c) sg) => d.nrm p.1 G (ta p.1) p.2))
    (hint : ∀ (c : ι) (sg : K →+* ℂ), MeasureTheory.Integrable (fun z : ReciprocityTheory.MultiplicativeHeights.BlockSphere d.D (d.N + 1) =>
        ∑ᶠ (P : Ω c →+* ℂ) (_ : P ∈ d.ST c sg (fun i j => ReciprocityTheory.MultiplicativeHeights.spherePoint (z i) j)),
          Real.log (d.nrm c G (ta c) P)) (ReciprocityTheory.MultiplicativeHeights.blockSphereProb d.D (d.N + 1))) :
    -(d.del * meanK (fun sg => Real.log (d.supN sg G ta))) -
        d.D * d.aG h G ta * (Real.log (d.N + 1 : ℕ) + 1 / 2) ≤ d.Hgt h G ta ∧
      (∑ᶠ la, d.NlaG h G ta la * logNorm la) / (Module.finrank ℚ K : ℝ) ≤
        d.Hgt h G ta + d.del * meanK (fun sg => Real.log (d.supN sg G ta)) +
          d.D * d.aG h G ta * (Real.log (d.N + 1 : ℕ) + 1 / 2) := by

  have hA : 0 ≤ (∑ᶠ la, d.NlaG h G ta la * logNorm la) / (Module.finrank ℚ K : ℝ) := by
    refine div_nonneg (finsum_nonneg fun la => mul_nonneg ?_ (logNorm_nonneg la)) (Nat.cast_nonneg _)
    exact Finset.sum_nonneg fun c _ => finsum_nonneg fun w => finsum_nonneg fun hw =>
      mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast hord c _ (d.admissible_over_prime hd h la c w hw).1)

  have hB : -(d.del * meanK (fun sg => Real.log (d.supN sg G ta))) ≤ meanK (d.Nsg G ta) := by
    unfold meanK
    rw [← mul_div_assoc, ← neg_div, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun sg _ => ?_) (Nat.cast_nonneg _)
    unfold Nsg del
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun c _ => d.four_sg hd h G ta hta sg (hbdd sg) c (hint c sg)

  have hC : -((d.D : ℝ) * d.aG h G ta * (Real.log (d.N + 1 : ℕ) + 1 / 2)) ≤ d.h0f h G ta := by
    unfold aG h0f
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    have k := d.sum_mult_logHeight_lower hd h G c (ta c) (hta c).1 (hta c).2 (fun v hv => hord c v hv)
    push_cast at k
    exact k
  have hH : d.Hgt h G ta = (∑ᶠ la, d.NlaG h G ta la * logNorm la) / (Module.finrank ℚ K : ℝ) +
      meanK (d.Nsg G ta) + d.h0f h G ta := rfl
  constructor
  · rw [hH]; linarith
  · rw [hH]; linarith
end ReciprocityTheory.ChartRestriction.G.T0.Data
