-- Prove2me | solution 1 for P2M_GlobalTheory_HL_CoordDatum_mem_inn__53c3259fe203
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T02:31:53.790351+00:00
-- url     : https://prove2.me/submissions/41281f8c-f14f-45ab-9c11-c028011e8f7b

import Mathlib
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_5b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GgNone
import Definitions.hex_9a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramePairCoordinatesTransportInnerData
import Theorems.hex_84.hex_50.Thm_GlobalTheory_HL_CoordDatum_mem_inn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc GlobalTheory.HL
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.CoordDatum
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r k : ℕ}
variable {P : LocNG.FPair H r} {S : Frames M.L r k} (c : Coord P S)
namespace GlobalTheory.HL.CoordDatum
theorem _root_.solution (f : Fin (r + 1) → V) (L : Submodule M.L.O (H.Wb f)) (x : H.perp (H.X f)) :
    c.e x ∈ c.inn f L ↔ H.mkW f x ∈ L := by
  rw [mem_inn]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨x.2, h⟩⟩
end GlobalTheory.HL.CoordDatum
