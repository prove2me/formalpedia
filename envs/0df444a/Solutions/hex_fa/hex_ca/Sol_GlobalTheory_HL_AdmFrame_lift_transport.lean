-- Prove2me | solution 1 for GlobalTheory.HL.AdmFrame.lift_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T04:35:23.853712+00:00
-- url     : https://prove2.me/submissions/68aeccb5-fbbb-4994-8132-f0fd16e81c6b

import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_cf.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralRowFrameMapIsometryStatement
import Definitions.hex_e8.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlueFrameCongruencesUnitriangularIntegralStatement
import Definitions.hex_93.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MovedReferenceFrameCongruentUnitriangularStatement
import Definitions.hex_03.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdmissibleIntegralFrameOfLocalTerms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.HL GlobalTheory.LocOver
open scoped Pointwise ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.AdmFrame
namespace GlobalTheory.HL.AdmFrame
theorem _root_.solution (D : D7) (γ : (VS D).V ≃ₗ[D.host.E] (VS D).V) (hγ : γ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT)
    (Λ₁ Λ₂ : Submodule (𝓞 D.host.E) (VS D).V) (h : Formalism.HermitianLatticesTheory.gmap γ Λ₁ = Λ₂) {T : D.host.E}
    (F : LFlag (VS D) D.R.rS T) (hL : IsLift Λ₁ F) : IsLift Λ₂ (mapLF γ F) := by
  unfold mapLF
  rw [dif_pos hγ]
  refine ⟨?_, ?_⟩
  · rw [← h]
    exact ⟨F.fl.z, hL.1, rfl⟩
  · show γ F.zt = γ F.fl.z
    rw [hL.2]
end GlobalTheory.HL.AdmFrame
