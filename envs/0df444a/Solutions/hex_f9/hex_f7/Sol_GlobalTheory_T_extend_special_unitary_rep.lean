-- Prove2me | solution 1 for GlobalTheory.T.extend_special_unitary_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:28:05.718219+00:00
-- url     : https://prove2.me/submissions/39cc2616-0c39-413d-a606-d5f08034da92

import Mathlib
import Definitions.hex_41.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExtendSpecialUnitaryRep
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_f6.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExtendSpecialUnitaryRepStatement
import Theorems.hex_cf.hex_37.Thm_GlobalTheory_SUExt_extends_to_U


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ), 1 ≤ n → ∀ (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (m : ℤ) (π' : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), IsURepOn (SUset ε) π' → (∀ z : ℂ, z ^ n = 1 → ∀ v, π' (z • (1 : Matrix (Fin n) (Fin n) ℂ)) v = z ^ m • v) → ∃ π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H), Ext ε m π' π ∧ IsURepOn (UJset ε) π := by
  first | exact @GlobalTheory.SUExt.extends_to_U | exact GlobalTheory.SUExt.extends_to_U | (intros; apply GlobalTheory.SUExt.extends_to_U <;> assumption)
end _root_.GlobalTheory.T
