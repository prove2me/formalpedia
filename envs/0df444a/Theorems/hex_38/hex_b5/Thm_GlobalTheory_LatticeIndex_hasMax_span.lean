-- Prove2me | Theorems.hex_38.hex_b5.Thm_GlobalTheory_LatticeIndex_hasMax_span
-- name    : GlobalTheory.LatticeIndex.hasMax_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:00:50.854136+00:00
-- url     : https://prove2.me/theorems/38b538cc-2eaf-5b91-8bd7-14bfefa5a49f
-- title:
--   Lattice Index: has Max span
-- statement:
--   The Lattice Index construction uses the has Max span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/IndexRangeMatrix.lean#L219-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/IndexRangeMatrix.lean#L219-L231

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_24.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IndexRangeMatrix
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.LatticeIndex
variable {R K Γ : Type} [CommRing R] [Field K] [Algebra R K] [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
variable {w}

theorem GlobalTheory.LatticeIndex.hasMax_span (hw : ∀ r : R, w (algebraMap R K r) ≤ 1) {s : Set K} {x : Γ} (h : ∀ y ∈ s, w y ≤ x)
    (h' : ∃ y ∈ s, w y = x) : HasMax w (Submodule.span R s) x := by sorry
