-- Prove2me | Theorems.hex_2a.hex_d4.Thm_GlobalTheory_CompanionTheory_LocDual_ExactAnn_exists_pairing
-- name    : GlobalTheory.CompanionTheory.LocDual.ExactAnn.exists_pairing
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:03:21.168726+00:00
-- url     : https://prove2.me/theorems/2ad429d1-9c82-5ffe-b1d0-dd3504eaa952
-- title:
--   Exact Ann: exists pairing
-- statement:
--   The Exact Ann construction uses the exists pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/MemOfMkMemRange.lean#L171-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/MemOfMkMemRange.lean#L171-L228

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_be.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_CupFlipContinuousCocycleStatement
import Definitions.hex_a9.hex_58.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_MemOfMkMemRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocDual GlobalTheory.CompanionTheory.LocDual.ExactAnn
variable {k : Type*} [Field k] {E E' F : Type*} [AddCommGroup E] [Module k E] [AddCommGroup E']
  [Module k E'] [AddCommGroup F] [Module k F]

theorem GlobalTheory.CompanionTheory.LocDual.ExactAnn.exists_pairing (Z : Submodule k E) (Z' : Submodule k E') (M C : Submodule k F)
    (cup : E →ₗ[k] E' →ₗ[k] F) (hM : ∀ a ∈ Z, ∀ b ∈ Z', cup a b ∈ M) (z0 : F)
    (hz0C : z0 ∉ C) (hline : ∀ z ∈ M, ∃ a : k, z - a • z0 ∈ C) :
    ∃ Φ : ↥Z →ₗ[k] ↥Z' →ₗ[k] k, ∀ (a : ↥Z) (b : ↥Z'), Φ a b = 0 ↔ cup a b ∈ C := by sorry
