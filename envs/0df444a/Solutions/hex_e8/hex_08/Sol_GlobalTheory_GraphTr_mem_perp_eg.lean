-- Prove2me | solution 1 for GlobalTheory.GraphTr.mem_perp_eg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:22:34.482581+00:00
-- url     : https://prove2.me/submissions/507bb925-c5aa-46de-8c9e-55acbe7fad34

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_54.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalIsometryExtendsLocalIsometry
import Definitions.hex_49.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalThetaGraphRationalIsometryMovedLattice
import Theorems.hex_7e.hex_40.Thm_GlobalTheory_GraphTr_h_eg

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
open GlobalTheory GlobalTheory.GraphTr
open Formalism.MainNotions.S.Loc
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r k : ℕ}
  {P : LocNG.FPair H r} {S : Frames M.L r k}
namespace GlobalTheory.GraphTr
theorem _root_.solution (c : WCoord P S) (g : V ≃ₗ[E] V) (hg : LocNG.IsUnitary H g) (W : Submodule E V) (y : V) :
    c.e (g y) ∈ perp M.L S.Hm ((W.map (g : V →ₗ[E] V)).map (c.e : V →ₗ[E] S.V)) ↔ y ∈ H.perp W := by
  constructor
  · intro h x hx
    have h1 := h (c.e (g x)) ⟨g x, ⟨x, hx, rfl⟩, rfl⟩
    rwa [h_eg c g hg] at h1
  · rintro h _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    show hf M.L S.Hm (c.e (g y)) (c.e (g x)) = 0
    rw [h_eg c g hg]
    exact h x hx
end GlobalTheory.GraphTr
