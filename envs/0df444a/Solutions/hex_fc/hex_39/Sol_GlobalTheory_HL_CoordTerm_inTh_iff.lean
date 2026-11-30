-- Prove2me | solution 1 for GlobalTheory.HL.CoordTerm.inTh_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:40:16.002024+00:00
-- url     : https://prove2.me/submissions/a59702f3-8d7b-4b16-bfe6-39d12c56fbe6

import Mathlib
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_5b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GgNone
import Definitions.hex_8f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemPerpSpan
import Definitions.hex_40.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanToZero
import Definitions.hex_ec.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFrameCoordinatesTransportInnerLatticesStatement
import Definitions.hex_b2.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramePairCoordinatesTransportInnerLatticesStatement
import Definitions.hex_3c.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermOverFrameCoordinates
import Theorems.hex_7f.hex_2c.Thm_GlobalTheory_HL_CoordTerm_mem_lat
import Theorems.hex_f4.hex_e5.Thm_GlobalTheory_HL_CoordTerm_mem_smulLat
import Theorems.hex_5b.hex_6f.Thm_GlobalTheory_HL_CoordInnerSnd_mem_lat
import Theorems.hex_51.hex_ed.Thm_GlobalTheory_HL_StdLat_mem_lat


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
noncomputable section
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.CoordTerm
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r k : ℕ}
variable {P : LocNG.FPair H r} {S : Frames M.L r k} (c : Coord P S)
namespace GlobalTheory.HL.CoordTerm
theorem _root_.solution (Λ : Submodule M.L.O V) (x : V) :
    S.InTh (c.lat Λ) (c.e x) ↔ x ∈ H.smulLat (algebraMap F E S.th) Λ := by
  rw [mem_smulLat]
  constructor
  · rintro ⟨w, hw, h⟩
    obtain ⟨z, rfl⟩ := c.e.surjective w
    exact ⟨z, (mem_lat c _ _).1 hw, c.e.injective (by rw [h, map_smul])⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨c.e z, (mem_lat c _ _).2 hz, by rw [map_smul]⟩
end GlobalTheory.HL.CoordTerm
