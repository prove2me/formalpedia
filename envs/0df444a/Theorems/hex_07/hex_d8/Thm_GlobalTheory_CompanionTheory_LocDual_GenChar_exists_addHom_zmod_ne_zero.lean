-- Prove2me | Theorems.hex_07.hex_d8.Thm_GlobalTheory_CompanionTheory_LocDual_GenChar_exists_addHom_zmod_ne_zero
-- name    : GlobalTheory.CompanionTheory.LocDual.GenChar.exists_addHom_zmod_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:03:16.919515+00:00
-- url     : https://prove2.me/theorems/07d8c910-93b8-5a40-9b0b-c1ba63407256
-- title:
--   Gen Char: exists add Hom zmod ne zero
-- statement:
--   The Gen Char construction uses the exists add Hom zmod ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/ExistsPerfectCharacterQuotient.lean#L12-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/ExistsPerfectCharacterQuotient.lean#L12-L61

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Definitions.hex_6b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatCardAddMonoidHomZmodLe
import Definitions.hex_a3.hex_89.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsPerfectCharacterQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocDual GlobalTheory.CompanionTheory.LocDual.GenChar

theorem GlobalTheory.CompanionTheory.LocDual.GenChar.exists_addHom_zmod_ne_zero {N : ℕ} [NeZero N] {A : Type} [AddCommGroup A]
    (hA : ∀ a : A, N • a = 0) {q : A} (hq : q ≠ 0) : ∃ f : A →+ ZMod N, f q ≠ 0 := by sorry
