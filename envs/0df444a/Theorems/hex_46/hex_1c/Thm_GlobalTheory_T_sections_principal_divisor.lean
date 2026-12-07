-- Prove2me | Theorems.hex_46.hex_1c.Thm_GlobalTheory_T_sections_principal_divisor
-- name    : GlobalTheory.T.sections_principal_divisor
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:09:18.396386+00:00
-- url     : https://prove2.me/theorems/461c81dd-e9ce-5d43-a5e3-bf51f1931bf8
-- title:
--   T: sections principal divisor
-- statement:
--   The T construction uses the sections principal divisor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionsPrincipalDivisorStatement.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionsPrincipalDivisorStatement.lean#L8-L10

import Mathlib
import Definitions.hex_2a.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsPrincipalDivisor
import Mathlib
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_fc.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsPrincipalDivisorStatement
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sections_principal_divisor : ∀ (X : Scheme.{0}) [IsIntegral X] (g : X.functionFieldˣ),
    (principal g).sections = Submodule.span Γ(X, ⊤) {(g : X.functionField)⁻¹} := by sorry
