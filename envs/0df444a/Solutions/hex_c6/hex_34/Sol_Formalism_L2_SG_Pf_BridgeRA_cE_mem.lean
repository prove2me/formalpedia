-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BridgeRA.cE_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:48:59.469614+00:00
-- url     : https://prove2.me/submissions/8e66d59e-2d9d-401e-97c8-e6d0927040ec

import Mathlib
import Definitions.hex_0d.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IotaDictAll
import Definitions.hex_2e.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_BridgeRA
import Theorems.hex_66.hex_96.Thm_Formalism_L2_SG_Pf_BridgeRat_Mo_le_Lf
import Theorems.hex_5d.hex_19.Thm_Formalism_L2_SG_Pf_unitaryCongruence_mL_Mo


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix Formalism.L2.SG.TermOp Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.NormCut Formalism.L2.SG.Pf.BridgeRat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BridgeRA
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.SG.Pf.BridgeRA
theorem _root_.solution (a : Fin D.R.rS) : ∃ c : ℕ, Nat.Coprime c X.B.g ∧
    (c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • incl X.B.I (X.crd (X.eX a)) ∈ X.B.I.Lf := by
  obtain ⟨c, hc, hcm⟩ := (X.basisApprox a).1
  refine ⟨c, hc, ?_⟩
  have hmL : mL X.B.I X.B.g ≤ X.B.I.Lf := (Mo_le_Lf X).trans' (mL_Mo X.B.I)
  have e : (c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • incl X.B.I (X.crd (X.eX a)) =
      (c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • X.e0 a - (c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • (X.e0 a - incl X.B.I (X.crd (X.eX a))) := by
    rw [smul_sub]; abel
  rw [e]
  refine sub_mem ?_ (hmL hcm)
  have : (c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • X.e0 a = (⟨_, natCast_mem _ c⟩ : IntAf X.B.I.F X.B.I.E) • X.e0 a := rfl
  rw [this]; exact Submodule.smul_mem _ _ (X.vectorsInLattice.1 a).1
end Formalism.L2.SG.Pf.BridgeRA
