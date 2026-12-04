-- Prove2me | solution 1 for GlobalTheory.Pst.EnlargeCoeff.incV_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:46:31.747072+00:00
-- url     : https://prove2.me/submissions/20645e72-67db-4711-9c9d-774f1ddf42a2

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_b3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CommuteIsNilpotentOfUnipotent
import Definitions.hex_9a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankLetterHomComp
import Definitions.hex_20.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyWeilDelignePotSemistableEnlargeCoefficie

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.Pst
open GlobalTheory.WeilDeligne TensorProduct Module Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.EnlargeCoeff
variable {l : ℕ} [Fact l.Prime] {L₁ L₂ : FinExt l} (hL : L₁.1 ≤ L₂.1) (m : ℕ)
variable {m}
namespace GlobalTheory.Pst.EnlargeCoeff
theorem _root_.solution (M : Matrix (Fin m) (Fin m) ↥L₁.1) (v : Fin m → ↥L₁.1) :
    incV hL m (M.mulVec v) = (M.map (IntermediateField.inclusion hL)).mulVec (incV hL m v) := by
  funext i
  exact RingHom.map_mulVec (IntermediateField.inclusion hL).toRingHom M v i
end GlobalTheory.Pst.EnlargeCoeff
