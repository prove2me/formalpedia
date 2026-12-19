-- Prove2me | Theorems.hex_11.hex_9e.Thm_UpperTheory_TNZ_stepL_cuspSupp
-- name    : UpperTheory.TNZ.stepL_cuspSupp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T13:37:10.736585+00:00
-- url     : https://prove2.me/theorems/119eea3c-ebd3-5688-99ab-4df6c65f5eec
-- title:
--   TNZ: step L cusp Supp
-- statement:
--   The TNZ construction uses the step L cusp Supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IwahoriTypeSupport/JacProd.lean#L34-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IwahoriTypeSupport/JacProd.lean#L34-L63

import Mathlib
import Definitions.hex_78.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IwahoriTypeSupport_TorusScalar
import Definitions.hex_01.hex_2d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_JacquetFiniteLength2
import Definitions.hex_c6.hex_4e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Tensor2
import Definitions.hex_56.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Subquotient2
import Definitions.hex_6d.hex_f9.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_SupportProduct
import Definitions.hex_84.hex_a8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IwahoriTypeSupport_JacProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ
open CuspidalSupport₂

theorem UpperTheory.TNZ.stepL_cuspSupp : StepL_cuspSupp := by sorry
