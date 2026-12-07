-- Prove2me | solution 1 for GlobalTheory.RoEq.mem_rat_stab_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:23:25.975523+00:00
-- url     : https://prove2.me/submissions/6cbc4504-5c21-47d0-abcb-7600382708a4

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_0f.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RatLinkPoints
import Definitions.hex_f5.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnipotentGroupsLatticesGlobalCoordinatesStatement
import Definitions.hex_ee.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MovedTermLatticeIsGlobalTermPhaseStatement
import Definitions.hex_42.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NumberFieldLatticeDeterminedByLocalLattices
import Definitions.hex_c4.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPointsTermAutomorphismsEqMovedStabilizer
import Theorems.hex_85.hex_09.Thm_GlobalTheory_RoEq_lat_map
import Theorems.hex_52.hex_8a.Thm_GlobalTheory_RoEq_map_eq_of_local
import Theorems.hex_d5.hex_f4.Thm_Formalism_FourierDecayAlt_P_A5x5_lat_map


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
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.RoEq
variable {D : D7} {Z : LocDat D} {T T' : D.host.E} {F0 : LFlag (VS D) D.R.rS T} {F0' : LFlag (VS D) D.R.rS T'}
  {FP : ∀ p : PlF D, LocNG.FPair (locH Z p) D.R.rS} {G : GFrames (placesOf Z) D.R.rS D.R.k}
  (c : GCoord Z F0 F0' FP G)
set_option maxHeartbeats 1000000
namespace GlobalTheory.RoEq
theorem _root_.solution (L : G.Lt) (hL : Submodule.IsLattice D.host.E L) (σ : G.GLV)
    (hx : ∀ p, ∃ g', (placesOf Z).Ext p σ g') :
    σ ∈ (placesOf Z).rat (fun p => MulAction.stabilizer (G.S p).GLV ((placesOf Z).lat p L)) ↔
      L.map ((σ : G.V →ₗ[D.host.E] G.V).restrictScalars (𝓞 D.host.E)) = L := by
  constructor
  · intro h
    refine map_eq_of_local (placesOf Z) L hL σ fun p => ?_
    obtain ⟨g', hg', he⟩ := (show ∀ p, ∃ g' ∈ MulAction.stabilizer (G.S p).GLV ((placesOf Z).lat p L),
      (placesOf Z).Ext p σ g' from h) p
    exact ⟨g', he, hg'⟩
  · intro h
    show ∀ p, ∃ g' ∈ MulAction.stabilizer (G.S p).GLV ((placesOf Z).lat p L), (placesOf Z).Ext p σ g'
    intro p
    obtain ⟨g', he⟩ := hx p
    refine ⟨g', ?_, he⟩
    rw [MulAction.mem_stabilizer_iff, ← lat_map (placesOf Z) p he L, h]
end GlobalTheory.RoEq
