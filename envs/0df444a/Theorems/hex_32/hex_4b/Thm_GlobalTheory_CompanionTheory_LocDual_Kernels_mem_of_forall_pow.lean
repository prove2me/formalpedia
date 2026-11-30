-- Prove2me | Theorems.hex_32.hex_4b.Thm_GlobalTheory_CompanionTheory_LocDual_Kernels_mem_of_forall_pow
-- name    : GlobalTheory.CompanionTheory.LocDual.Kernels.mem_of_forall_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:02:54.329159+00:00
-- url     : https://prove2.me/theorems/324b955e-0515-5f3d-ab7c-463d68c377db
-- title:
--   Kernels: mem of forall pow
-- statement:
--   The Kernels construction uses the mem of forall pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/ExistsFinsetSep.lean#L13-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/ExistsFinsetSep.lean#L13-L38

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_be.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_CupFlipContinuousCocycleStatement
import Definitions.hex_b9.hex_81.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsDualLatticesStatement
import Definitions.hex_fc.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_LatticeOpenCompactNhdsBasisStatement
import Definitions.hex_b1.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsFinsetSep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocDual GlobalTheory.CompanionTheory.LocDual.Kernels

theorem GlobalTheory.CompanionTheory.LocDual.Kernels.mem_of_forall_pow {O M : Type} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [AddCommGroup M] [Module O M] (Λ E : Submodule O M) (hΛ : Λ.FG) (ϖ : O) (hϖ : ¬ IsUnit ϖ)
    (w : M) (h : ∀ n : ℕ, ∃ e ∈ E, ∃ t ∈ Λ, w = e + ϖ ^ n • t) : w ∈ E := by sorry
