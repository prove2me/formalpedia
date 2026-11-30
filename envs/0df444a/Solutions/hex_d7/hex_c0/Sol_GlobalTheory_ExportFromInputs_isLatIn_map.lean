-- Prove2me | solution 1 for GlobalTheory.ExportFromInputs.isLatIn_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:46:34.415151+00:00
-- url     : https://prove2.me/submissions/5233d657-0975-4be5-bd95-01f02e7d16dc

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCommensurableOfIsLatIn
import Definitions.hex_07.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenRBaseChangeSubquotient
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_c2.hex_95.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_MemTypeSubspaceIffUnipotentCharacter
import Definitions.hex_9a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLatInOfIndexLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen Formalism.MainNotions.IntegralHeckeForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.ExportFromInputs
namespace GlobalTheory.ExportFromInputs
theorem _root_.solution {R W W' : Type} [CommRing R] [AddCommGroup W] [Module R W] [AddCommGroup W']
    [Module R W'] (f : W →ₗ[R] W') {M V : Submodule R W} (h : IsLatIn M V) :
    IsLatIn (M.map f) (V.map f) := by
  refine ⟨h.1.map f, Submodule.map_mono h.2.1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨c, hc, hy⟩ := h.2.2 x hx
  exact ⟨c, hc, c • x, hy, map_smul _ _ _⟩
end GlobalTheory.ExportFromInputs
