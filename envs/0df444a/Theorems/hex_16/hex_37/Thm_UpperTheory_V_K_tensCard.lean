-- Prove2me | Theorems.hex_16.hex_37.Thm_UpperTheory_V_K_tensCard
-- name    : UpperTheory.V.K.tensCard
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:44:01.775836+00:00
-- url     : https://prove2.me/theorems/163771e8-116d-5ad0-b506-85c1a94b10e1
-- title:
--   K: tens Card
-- statement:
--   The K construction uses the tens Card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeneratorCountTuples/TensCard.lean#L9-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeneratorCountTuples/TensCard.lean#L9-L31

import Mathlib
import Definitions.hex_07.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LengthEqLengthInvariantsOfTorsionLevels
import Definitions.hex_fd.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_TensSurj
import Definitions.hex_f6.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_TensTors
import Definitions.hex_8b.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_TensCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory.TateLimit

theorem UpperTheory.V.K.tensCard :
    ∀ (l : ℕ) [Fact l.Prime] (H : Type) [AddCommGroup H] [Finite (AddCommGroup.torsion H)] (Y : Submodule ℤ_[l] (ℤ_[l] ⊗[ℤ] H)) [Finite Y], Nat.card Y ≤ Nat.card (AddCommGroup.torsion H) := by sorry
