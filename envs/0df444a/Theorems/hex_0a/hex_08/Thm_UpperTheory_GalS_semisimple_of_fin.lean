-- Prove2me | Theorems.hex_0a.hex_08.Thm_UpperTheory_GalS_semisimple_of_fin
-- name    : UpperTheory.GalS.semisimple_of_fin
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:18:53.33383+00:00
-- url     : https://prove2.me/theorems/0a088086-baaf-5ba8-bb17-fc105b420323
-- title:
--   Gal S: semisimple of fin
-- statement:
--   The Gal S construction uses the semisimple of fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/SemisimpleOfFin.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/SemisimpleOfFin.lean#L31-L37

import Mathlib
import Definitions.hex_14.hex_d8.Def_Development_DiscreteGroups_GlobalIrreducibility_DzTame
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_f3.hex_bc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_SemisimpleOfFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne Module
open UpperTheory UpperTheory.GalS

theorem UpperTheory.GalS.semisimple_of_fin {K : Type} [Field K] [CharZero K] {n : ℕ} {M : GL (Fin n) K} (h : IsOfFinOrder M) :
    Module.End.IsSemisimple (Matrix.toLin' (M : Matrix (Fin n) (Fin n) K)) := by sorry
