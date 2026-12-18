-- Prove2me | solution 1 for GlobalTheory.CxForm.HolAtlas.HSm.fil_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-17T22:56:19.620102+00:00
-- url     : https://prove2.me/submissions/ad958341-506e-473a-934b-9ab1523208a4

import Mathlib
import Definitions.hex_eb.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DifferentiableAtDirD
import Definitions.hex_9a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjFsBasisOfUnitary
import Definitions.hex_75.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExactFormsLeClosedForms
import Theorems.hex_05.hex_7f.Thm_GlobalTheory_CxForm_holGe_anti


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.HolAtlas
variable {M M' M'' : Type} [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace M''] {n n' n'' : ℕ}
  (A : HolAtlas M n) (A' : HolAtlas M' n') (A'' : HolAtlas M'' n'')
variable {A}
open GlobalTheory.CxForm.HolAtlas.HSm
namespace GlobalTheory.CxForm.HolAtlas.HSm
theorem _root_.solution {p q k : ℕ} (h : p ≤ q) : fil A q k ≤ fil A p k := by
  rintro _ ⟨α, hα, rfl⟩
  exact ⟨α, typeGe_iff.2 fun x => holGe_anti h (typeGe_iff.1 hα x), rfl⟩
end GlobalTheory.CxForm.HolAtlas.HSm
