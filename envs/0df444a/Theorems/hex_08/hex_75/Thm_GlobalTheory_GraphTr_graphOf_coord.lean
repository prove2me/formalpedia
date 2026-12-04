-- Prove2me | Theorems.hex_08.hex_75.Thm_GlobalTheory_GraphTr_graphOf_coord
-- name    : GlobalTheory.GraphTr.graphOf_coord
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:10:34.581673+00:00
-- url     : https://prove2.me/theorems/08757900-07a9-5fa8-ab75-b76ec243bc98
-- title:
--   Graph Tr: graph Of coord
-- statement:
--   The Graph Tr construction uses the graph Of coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalThetaGraphRationalIsometryMovedLattice.lean#L235-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalThetaGraphRationalIsometryMovedLattice.lean#L235-L265

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_54.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalIsometryExtendsLocalIsometry
import Definitions.hex_49.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalThetaGraphRationalIsometryMovedLattice
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.GraphTr.graphOf_coord (c : WCoord P S) (g : V ≃ₗ[E] V) (hg : LocNG.IsUnitary H g) (Λ0 : Submodule M.L.O V)
    (X1 X2 : Submodule E V) (hX1 : S.X = (X1.map (g : V →ₗ[E] V)).map (c.e : V →ₗ[E] S.V))
    (hX2 : S.X' = (X2.map (g : V →ₗ[E] V)).map (c.e : V →ₗ[E] S.V)) (θ : F) (hθ : S.th = θ)
    (q : S.V × S.V) :
    q ∈ S.graphOf (c.lat (LocNG.img g Λ0)) ↔ ∃ y' ∈ Λ0, ∃ y ∈ Λ0, y' ∈ H.perp X2 ∧ y ∈ H.perp X1 ∧
      y' - g.symm (c.e.symm q.1) ∈ X2 ∧ y - g.symm (c.e.symm q.2) ∈ X1 ∧
      ∃ v ∈ Λ0, y' - y = algebraMap F E θ • v := by sorry
