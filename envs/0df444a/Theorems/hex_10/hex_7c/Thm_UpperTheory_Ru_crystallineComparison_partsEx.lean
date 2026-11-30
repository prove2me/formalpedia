-- Prove2me | Theorems.hex_10.hex_7c.Thm_UpperTheory_Ru_crystallineComparison_partsEx
-- name    : UpperTheory.Ru.crystallineComparison.partsEx
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:55:22.359949+00:00
-- url     : https://prove2.me/theorems/107c0201-92d2-5ea4-977a-93f341a145ed
-- title:
--   crystalline Comparison: parts Ex
-- statement:
--   The crystalline Comparison construction uses the parts Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/PullbackDecomposition.lean#L93-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/PullbackDecomposition.lean#L93-L148

import Definitions.hex_19.hex_4b.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_CrystallineComparison
import Definitions.hex_8a.hex_bb.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_PullbackDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison
open UpperTheory UpperTheory.Ru UpperTheory.Ru.crystallineComparison
variable {l : ℕ} [Fact l.Prime]

theorem UpperTheory.Ru.crystallineComparison.partsEx :
    UpperTheory.Ru.crystallineComparison.PartsEx := by sorry
