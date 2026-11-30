-- Prove2me | Theorems.hex_38.hex_ee.Thm_GlobalTheory_T_rowPolarization_mem_of_isGLSchemeSubmodule
-- name    : GlobalTheory.T.rowPolarization_mem_of_isGLSchemeSubmodule
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:48:52.47171+00:00
-- url     : https://prove2.me/theorems/38eed15b-b7fe-5d20-a029-65a95ea43bba
-- title:
--   T: row Polarization mem of is GLScheme Submodule
-- statement:
--   The T construction uses the row Polarization mem of is GLScheme Submodule property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RowPolarizationMemOfIsGLSchemeSubmoduleStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RowPolarizationMemOfIsGLSchemeSubmoduleStatement.lean#L7-L8

import Mathlib
import Definitions.hex_83.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RowPolarizationMemOfIsGLSchemeSubmodule
import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodTopBot
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_f0.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RowPolarizationMemOfIsGLSchemeSubmoduleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions GlobalTheory.Alc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rowPolarization_mem_of_isGLSchemeSubmodule : ∀ (k : Type) [Field k] (N : ℕ) (lam : DomWeight N) (M : Submodule k (MvPolynomial (Fin N × Fin N) k)), GlobalTheory.Published.IsGLSubmodule k N lam M → ∀ a b : Fin N, a ≠ b → ∀ f ∈ M, rowE k N N a b f ∈ M := by sorry
