-- Prove2me | Theorems.hex_07.hex_e1.Thm_UpperTheory_totalExact_of_columnExact
-- name    : UpperTheory.totalExact_of_columnExact
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:46:21.091072+00:00
-- url     : https://prove2.me/theorems/07e1c436-1381-5a30-8a17-fa5d08380f16
-- title:
--   Upper Theory: total Exact of column Exact
-- statement:
--   The Upper Theory construction uses the total Exact of column Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/TotalExactOfColumnExact.lean#L122-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/TotalExactOfColumnExact.lean#L122-L169

import Mathlib
import Definitions.hex_5b.hex_30.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_FaceRes
import Definitions.hex_de.hex_02.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_TotalExactOfColumnExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut UpperTheory.Et.Prd

theorem UpperTheory.totalExact_of_columnExact :
    ∀ (C C' : DC) (Φ : C.Hom C'), C.Ok → C'.Ok → Φ.Ok → (∀ p, Φ.ColEx p) → Φ.TotEx := by sorry
