-- Prove2me | solution 1 for GlobalTheory.PerpModulus.pairMap_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:31:11.51614+00:00
-- url     : https://prove2.me/submissions/9161d5b7-ad96-44aa-9949-e7f34318a4b2

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_a3.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SignedFormOrthogonalFinrankDetUnitary
import Theorems.hex_c4.hex_74.Thm_GlobalTheory_PerpModulus_rank_basisMat
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.PerpModulus
open GlobalTheory.FlagLeviGroup
open scoped ComplexOrder
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.PerpModulus
theorem _root_.solution (V : Submodule ℂ (Fin n → ℂ)) : Function.Surjective (pairMap ε V) := by
  have hJ : IsUnit (Formalism.REAL.Jm ε).det :=
    Matrix.isUnit_det_of_right_inverse (Formalism.REAL.Jm_mul_self ε)
  have hrk : ((basisMat V)ᴴ * Formalism.REAL.Jm ε).rank = Module.finrank ℂ V := by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hJ, Matrix.rank_conjTranspose, rank_basisMat]
  unfold Matrix.rank at hrk
  have htop : LinearMap.range (pairMap ε V) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    exact hrk
  exact LinearMap.range_eq_top.mp htop
end GlobalTheory.PerpModulus
