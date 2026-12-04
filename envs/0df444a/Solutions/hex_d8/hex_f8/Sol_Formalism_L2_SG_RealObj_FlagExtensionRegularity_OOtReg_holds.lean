-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.FlagExtensionRegularity.OOtReg_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:07:34.802426+00:00
-- url     : https://prove2.me/submissions/70c989f8-b498-4aeb-9857-e39c1df73559

import Mathlib
import Definitions.hex_75.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HermitianBlockSpans
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
import Definitions.hex_e5.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_FlagExtensionRegularity
import Theorems.hex_71.hex_f8.Thm_Formalism_L2_SG_RealObj_FlagExtensionRegularity_flag_ext
import Theorems.hex_cb.hex_63.Thm_Formalism_L2_SG_RealObj_FlagExtensionRegularity_fundOf_univ
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ComplexConjugate
open Matrix
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.FlagExtensionRegularity
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.RealObj.HermitianBlockSpans Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
variable {X} {u u' : D.what₂.Word} {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
variable (X u u')
namespace Formalism.L2.SG.RealObj.FlagExtensionRegularity
theorem _root_.solution (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
    (F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) (what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)) :
    OOtReg X u u' F0 F0' what₂ rows' := by
  intro hFT
  obtain ⟨he, hz, he', hz'⟩ := hFT
  obtain rfl : F0 = X.Fu u := flag_ext _ _ ((funext he).trans (X.Fu_e u).symm) (hz.trans (X.flagZVector u).symm)
  obtain rfl : F0' = X.Fu u' := flag_ext _ _ ((funext he').trans (X.Fu_e u').symm) (hz'.trans (X.flagZVector u').symm)
  intro t hreg
  unfold TermOp.OOt OOinf
  rw [fundOf_univ t hreg]
end Formalism.L2.SG.RealObj.FlagExtensionRegularity
