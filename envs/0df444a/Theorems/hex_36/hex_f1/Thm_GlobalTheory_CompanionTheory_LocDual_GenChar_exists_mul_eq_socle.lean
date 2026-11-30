-- Prove2me | Theorems.hex_36.hex_f1.Thm_GlobalTheory_CompanionTheory_LocDual_GenChar_exists_mul_eq_socle
-- name    : GlobalTheory.CompanionTheory.LocDual.GenChar.exists_mul_eq_socle
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:03:20.776718+00:00
-- url     : https://prove2.me/theorems/36f1e8f2-0aa6-5998-a2ec-6f2af5b0b499
-- title:
--   Gen Char: exists mul eq socle
-- statement:
--   The Gen Char construction uses the exists mul eq socle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/ExistsPerfectCharacterQuotient.lean#L63-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/ExistsPerfectCharacterQuotient.lean#L63-L80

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

theorem GlobalTheory.CompanionTheory.LocDual.GenChar.exists_mul_eq_socle {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {ϖ : O} (hϖ : Irreducible ϖ) (s : ℕ) {x : O ⧸ Ideal.span {ϖ ^ (s + 1)}} (hx : x ≠ 0) :
    ∃ o, o * x = Ideal.Quotient.mk (Ideal.span {ϖ ^ (s + 1)}) (ϖ ^ s) := by sorry
