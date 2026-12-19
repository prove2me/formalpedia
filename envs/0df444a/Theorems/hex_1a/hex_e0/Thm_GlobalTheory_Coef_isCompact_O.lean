-- Prove2me | Theorems.hex_1a.hex_e0.Thm_GlobalTheory_Coef_isCompact_O
-- name    : GlobalTheory.Coef.isCompact_O
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T12:02:36.691267+00:00
-- url     : https://prove2.me/theorems/1ae009e3-20e9-50f7-aa12-8de72ccce47f
-- title:
--   Coef: is Compact O
-- statement:
--   The Coef construction uses the is Compact O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AlgebraMapPadicIntQbarContinuous.lean#L13-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AlgebraMapPadicIntQbarContinuous.lean#L13-L35

import Definitions.hex_54.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ShCocOn
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLocallyConstantCycMod
import Definitions.hex_08.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraMapPadicIntQbarContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.KA
open scoped Matrix
open GlobalTheory

theorem GlobalTheory.Coef.isCompact_O (l : ℕ) [Fact l.Prime] (c : Coef l) :
    IsCompact ((c.O : Set (Qbar l))) := by sorry
