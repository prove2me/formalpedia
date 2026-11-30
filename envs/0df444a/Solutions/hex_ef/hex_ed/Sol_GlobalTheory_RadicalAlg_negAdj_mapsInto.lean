-- Prove2me | solution 1 for GlobalTheory.RadicalAlg.negAdj_mapsInto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:44:51.533737+00:00
-- url     : https://prove2.me/submissions/3e3428da-a753-49da-83ec-f455ac1aa87a

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_f2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SqSumEqSumSqAddTwoMulSumLt
import Definitions.hex_3a.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi
import Theorems.hex_40.hex_7a.Thm_GlobalTheory_RadicalAlg_negAdj_apply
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
open GlobalTheory GlobalTheory.RadicalAlg
open Formalism.REAL
variable {n : ℕ} (ε : Fin n → Bool)
namespace GlobalTheory.RadicalAlg
theorem _root_.solution {U T : Submodule ℂ (Fin n → ℂ)} {X : Matrix (Fin n) (Fin n) ℂ}
    (h : Matrix.toLin' X ∈ mapsInto U T) :
    Matrix.toLin' (negAdj ε X) ∈ mapsInto (perp ε T) (perp ε U) := by
  intro y hy x hx
  have := hy _ (h x hx)
  rw [Matrix.toLin'_apply, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec] at this
  rw [Matrix.toLin'_apply, mulVec_mulVec, negAdj_apply, mul_neg, ← mul_assoc, ← mul_assoc, Jm_mul_self,
    one_mul, neg_mulVec, dotProduct_neg, this, neg_zero]
end GlobalTheory.RadicalAlg
