-- Prove2me | Theorems.hex_14.hex_70.Thm_GlobalTheory_LatticeIndex_det_cols
-- name    : GlobalTheory.LatticeIndex.det_cols
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:00:07.906159+00:00
-- url     : https://prove2.me/theorems/14700092-ffff-5b19-b5af-b9577a6d9092
-- title:
--   Lattice Index: det cols
-- statement:
--   The Lattice Index construction uses the det cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/IndexRangeMatrix.lean#L255-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/IndexRangeMatrix.lean#L255-L261

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_24.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IndexRangeMatrix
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
variable {E : Type} [Field E] [NumberField E] {n : ℕ}

theorem GlobalTheory.LatticeIndex.det_cols {m : Matrix (Fin n) (Fin n) E} {a : E} {v u : Fin n → Fin n → E} (h : ∀ i, a • v i = m.mulVec (u i)) :
    a ^ n * Matrix.det (Matrix.of fun i j => v j i) = m.det * Matrix.det (Matrix.of fun i j => u j i) := by sorry
