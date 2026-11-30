-- Prove2me | Theorems.hex_48.hex_89.Thm_Formalism_L2_GlobalTheoryTheory_Br_eN_map
-- name    : Formalism.L2.GlobalTheoryTheory.Br.eN_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:21:27.9775+00:00
-- url     : https://prove2.me/theorems/4889a964-6cc6-49a4-b328-87107737a2cf
-- title:
--   Br: e N map
-- statement:
--   The Br construction uses the e N map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/ExtendOneMulVecSingleLast.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/ExtendOneMulVecSingleLast.lean#L43-L46

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.Block
import Mathlib.Algebra.BigOperators.Fin
import Definitions.hex_a1.hex_7d.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ExtendOneMulVecSingleLast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Matrix
variable {R : Type} [CommRing R] {n : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.Br.eN_map {E : Type} [Field E] (φ : E →+* R) : (inclusionAlt : Matrix (Fin (n + 1)) (Fin n) E).map φ = inclusionAlt := by sorry
