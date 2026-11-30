-- Prove2me | solution 1 for GlobalTheory.HL.FrameChange.coef_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T08:37:29.269484+00:00
-- url     : https://prove2.me/submissions/c1e45265-c477-455c-91c0-ffb946ccf4d1

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_40.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDoubleCosetTermBasicFacts
import Definitions.hex_4b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermFramesCongrModThetaUnitriangular
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL MeasureTheory
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.FrameChange
namespace GlobalTheory.HL.FrameChange
theorem _root_.solution {ι M R : Type*} [CommRing R] [AddCommGroup M] [Module R M] {v : ι → M}
    (hv : LinearIndependent R v) {s : Set ι} {x : ι} (hx : x ∉ s) {c : R}
    (h : c • v x ∈ Submodule.span R (v '' s)) : c = 0 := by
  rw [Finsupp.mem_span_image_iff_linearCombination] at h
  obtain ⟨l, hl, e⟩ := h
  have h2 : Finsupp.single x c = l := hv (by rw [e, Finsupp.linearCombination_single])
  have h3 := congrArg (fun l : ι →₀ R => l x) h2
  simp only [Finsupp.single_eq_same] at h3
  rw [h3]
  exact (Finsupp.mem_supported' _ _).1 hl x hx
end GlobalTheory.HL.FrameChange
