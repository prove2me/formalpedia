-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.hilbert_schmidt_add_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:56:13.696425+00:00
-- url     : https://prove2.me/submissions/4f408fb3-04be-44ff-9f27-2e925faf9c10

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_1a.hex_61.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PrimeIdealNormRpowSumLe
import Definitions.hex_f9.hex_1d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ShiftedParametersOfDifferingLetters
import Theorems.hex_2e.hex_96.Thm_Formalism_MainNotions_BridgeLemma_hilbert_schmidt_eq_sum_basis
import Theorems.hex_2a.hex_15.Thm_Formalism_MainNotions_BridgeLemma_sq_le_weighted_sum_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.UnitaryVolumeMass NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {Wp Wq : Type*} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (X Y : Wq →L[ℂ] Wp) {t : ℝ} (ht : 0 < t) :
    hsNormSq (X + Y) ≤ (1 + t) * hsNormSq Y + (1 + 1 / t) * hsNormSq X := by
  rw [hilbert_schmidt_eq_sum_basis, hilbert_schmidt_eq_sum_basis, hilbert_schmidt_eq_sum_basis, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [ContinuousLinearMap.add_apply]
  exact sq_le_weighted_sum_sq _ _ _ t (norm_nonneg _) (norm_add_le _ _) ht
end Formalism.MainNotions.BridgeLemma
