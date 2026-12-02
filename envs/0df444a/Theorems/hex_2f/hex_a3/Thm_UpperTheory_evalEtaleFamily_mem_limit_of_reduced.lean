-- Prove2me | Theorems.hex_2f.hex_a3.Thm_UpperTheory_evalEtaleFamily_mem_limit_of_reduced
-- name    : UpperTheory.evalEtaleFamily_mem_limit_of_reduced
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:42:44.034943+00:00
-- url     : https://prove2.me/theorems/2fa38da1-98f9-508e-82b6-4ea2d6030523
-- title:
--   Upper Theory: eval Etale Family mem limit of reduced
-- statement:
--   The Upper Theory construction uses the eval Etale Family mem limit of reduced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/EtaleIdempotents/EvalEtaleFamilyMemLimitOfReduced.lean#L6-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/EtaleIdempotents/EvalEtaleFamilyMemLimitOfReduced.lean#L6-L17

import Definitions.hex_25.hex_24.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_VecZero
import Definitions.hex_02.hex_71.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimAlg
import Definitions.hex_07.hex_65.Def_Development_AutomorphicArithmetic_EtaleIdempotents_EvalEtaleFamilyMemLimitOfReduced
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry GroundTheory.PAdicHodge CrystallineSemistableComparison TensorProduct GlobalTheory.LogCris DividedPowers UpperTheory.Ru.crystallineComparison

theorem UpperTheory.evalEtaleFamily_mem_limit_of_reduced :
    ∀ {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (e : E.EtFam l K), e.Red → ∀ (M : Model l K) (j : ℕ) {ι : Type} [Fintype ι] (v : ι → M.T j) (c : ι → Acris l),
        (fun n => evE e M j n v c) ∈ (M.MS j).lim := by sorry
