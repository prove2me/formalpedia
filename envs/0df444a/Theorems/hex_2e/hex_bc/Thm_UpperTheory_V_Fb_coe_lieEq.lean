-- Prove2me | Theorems.hex_2e.hex_bc.Thm_UpperTheory_V_Fb_coe_lieEq
-- name    : UpperTheory.V.Fb.coe_lieEq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T22:01:37.164542+00:00
-- url     : https://prove2.me/theorems/2ebcfce6-fc5c-5443-bac9-e7d907041adc
-- title:
--   Fb: coe lie Eq
-- statement:
--   The Fb construction uses the coe lie Eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/SiegelHeights/InfEmbGrpEq.lean#L44-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/SiegelHeights/InfEmbGrpEq.lean#L44-L44

import Definitions.hex_c1.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RealCusp
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_f2.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_InfEmbGrpEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open UpperTheory UpperTheory.V UpperTheory.V.Fb
variable (E : Type) [Field E] [NumberField E] [IsTotallyReal E] (a : ℕ)
variable {E a}

theorem UpperTheory.V.Fb.coe_lieEq (X : TR.Lie E a) : (lieEq E a X : ArchMatrix E a) = matEq E a (Matrix.of X) := by sorry

attribute [defeq] UpperTheory.V.Fb.coe_lieEq
