-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.F6.c8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:49:31.078928+00:00
-- url     : https://prove2.me/submissions/03bbb6c6-6b57-449f-a2a3-64eb66724870

import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_bb.hex_4c.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DescendingProdEqFactorialChoose
import Definitions.hex_e0.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExponentFactorialAddSingleOne
import Definitions.hex_40.hex_35.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorLatticeScaling
import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
import Definitions.hex_2b.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolynomialMemWeightSpaceIff
import Definitions.hex_47.hex_ba.Def_Formalism_GrowthSums_FactorialBaseGrowth_Coarse
import Definitions.hex_14.hex_ae.Def_Formalism_GrowthSums_FactorialBaseGrowth_Harmonic
import Definitions.hex_7a.hex_64.Def_Formalism_GrowthSums_FactorialBaseGrowth_LogCoef
import Definitions.hex_d0.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MahPadicGeOfDvd
import Definitions.hex_0e.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_BinomialExpansionCoeffZeroOfDeg
import Definitions.hex_1a.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MemBoundedDegreeExponentsIff
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_e7.hex_c7.Def_Lemmata_MiscLemmasE_Imports
import Definitions.hex_17.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_InitialMinorTransposeMemHighestWeight
import Theorems.hex_1a.hex_99.Thm_Formalism_MainNotions_G_Joints_F6_c3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.F6
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
namespace Formalism.MainNotions.G.Joints.F6
theorem _root_.solution (p n' : ℕ) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (S0 : UniformizedDVR p O)
    (hG : AdmissibleDVR p n' O) (n : ℕ) [NeZero n] (ι : Type) [Fintype ι] (LL : Letters ι) (N : ℕ) (Ss : Fin N → Set ι) :
    ∀ (T : Finset (Fin N → Fin n → ℤ)) (d : ι → ℕ) (i : Fin N),
          (∀ t ∈ T, ellWt (t i) ≤ degIn d (Ss i)) →
          ((T.sup fun t =>
              N0 n * deF p n (ellOf (glOps (KK O) n LL (Ss i)) (Pol (KK O) n d) + ellWt (t i)) : ℕ) : ℝ) ≤
            (N0 n : ℝ) * Real.logb p (2 * (degIn d (Ss i) : ℝ) + n) := by
  intro T d i hT
  have hp1 : 1 < p := hG.prime.one_lt
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  have h3 := c3 p n' O S0 hG n ι LL N Ss d i
  have hle : (T.sup fun t =>
      N0 n * deF p n (ellOf (glOps (KK O) n LL (Ss i)) (Pol (KK O) n d) + ellWt (t i))) ≤
      N0 n * Nat.log p (2 * degIn d (Ss i) + n) := by
    apply Finset.sup_le
    intro t ht
    apply Nat.mul_le_mul_left
    unfold deF
    apply Nat.log_mono_right
    have := hT t ht
    omega
  have hlog : (Nat.log p (2 * degIn d (Ss i) + n) : ℝ) ≤ Real.logb p (2 * (degIn d (Ss i) : ℝ) + n) := by
    have h := Real.natLog_le_logb (2 * degIn d (Ss i) + n) p
    push_cast at h
    exact h
  calc ((T.sup fun t =>
              N0 n * deF p n (ellOf (glOps (KK O) n LL (Ss i)) (Pol (KK O) n d) + ellWt (t i)) : ℕ) : ℝ)
      ≤ ((N0 n * Nat.log p (2 * degIn d (Ss i) + n) : ℕ) : ℝ) := by exact_mod_cast hle
    _ = (N0 n : ℝ) * (Nat.log p (2 * degIn d (Ss i) + n) : ℝ) := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
end Formalism.MainNotions.G.Joints.F6
