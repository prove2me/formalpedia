-- Prove2me | Theorems.hex_3a.hex_2c.Thm_GlobalTheory_LatticeIndex_hasMax_prod
-- name    : GlobalTheory.LatticeIndex.hasMax_prod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:00:23.173127+00:00
-- url     : https://prove2.me/theorems/3a2c3dbd-f299-5799-b57b-cc6bee9be05e
-- title:
--   Lattice Index: has Max prod
-- statement:
--   The Lattice Index construction uses the has Max prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/IndexRangeMatrix.lean#L244-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/IndexRangeMatrix.lean#L244-L249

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

theorem GlobalTheory.LatticeIndex.hasMax_prod (hw : ∀ r : R, w (algebraMap R K r) ≤ 1) {ι : Type} (s : Finset ι) (I : ι → Submodule R K)
    (x : ι → Γ) (h : ∀ i, HasMax w (I i) (x i)) : HasMax w (∏ i ∈ s, I i) (∏ i ∈ s, x i) := by sorry
