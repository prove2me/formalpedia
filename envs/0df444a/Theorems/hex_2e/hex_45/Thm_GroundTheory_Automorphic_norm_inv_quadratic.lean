-- Prove2me | Theorems.hex_2e.hex_45.Thm_GroundTheory_Automorphic_norm_inv_quadratic
-- name    : GroundTheory.Automorphic.norm_inv_quadratic
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T01:36:15.564895+00:00
-- url     : https://prove2.me/theorems/2e45cab1-b83c-48ef-8abc-62dc86678fec
-- title:
--   Automorphic: norm inv quadratic
-- statement:
--   The Automorphic construction uses the norm inv quadratic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianClassification.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianClassification.lean#L33-L36

import Mathlib
import Definitions.hex_42.hex_bc.Def_GroundTheory_AutomorphicForms_HermitianDisc
import Definitions.hex_63.hex_84.Def_GroundTheory_AutomorphicForms_HermitianWittExtension
import Definitions.hex_c8.hex_74.Def_GroundTheory_AutomorphicForms_HermitianSplit
import Definitions.hex_a4.hex_eb.Def_GroundTheory_LocalFields_HerbrandLocal
import Definitions.hex_0c.hex_c8.Def_GroundTheory_LocalFields_FiniteExtension
import Definitions.hex_c7.hex_99.Def_GroundTheory_LocalFields_UnramifiedHensel
import Definitions.hex_49.hex_8c.Def_GroundTheory_AutomorphicForms_HermitianClassification
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module GroundTheory.LocalField ValuativeRel IsLocalRing Polynomial
variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]

theorem GroundTheory.Automorphic.norm_inv_quadratic (z : E) : Algebra.norm F z⁻¹ = (Algebra.norm F z)⁻¹ := by sorry
