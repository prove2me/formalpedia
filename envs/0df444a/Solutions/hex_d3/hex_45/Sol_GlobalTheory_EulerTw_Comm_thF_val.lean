-- Prove2me | solution 1 for GlobalTheory.EulerTw.Comm.thF_val
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T04:40:31.185227+00:00
-- url     : https://prove2.me/submissions/6cacfdfd-84b2-4792-85e8-cda3f1796c16

import Mathlib
import Definitions.hex_1c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceFiniteAdeleRing
import Definitions.hex_fd.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommuteOfCommuteSeparableCharpoly
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_47.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjSrcMemOrb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.EulerTw GlobalTheory.EulerTw.Comm
open GlobalTheory.EulerTw
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem solution (g : GL (Fin n) (FiniteAdeleRing (𝓞 E) E)) :
    (thF E n g).val = (PhiU n _).val * (((g⁻¹).val.map (GlobalTheory.ThetaPull.cFin E))ᵀ) * ((PhiU n _)⁻¹).val := by
  exact rfl
