-- Prove2me | Theorems.hex_0b.hex_f0.Thm_GlobalTheory_SerOSys_repIso_of_zIdem_eq_of_simple
-- name    : GlobalTheory.SerOSys.repIso_of_zIdem_eq_of_simple
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:16:25.034519+00:00
-- url     : https://prove2.me/theorems/0bf0d12d-dd6f-5c95-b77f-8764ca445365
-- title:
--   Ser OSys: rep Iso of z Idem eq of simple
-- statement:
--   The Ser OSys construction uses the rep Iso of z Idem eq of simple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RepIsoOfSimpleOfCentralIdempotentEq.lean#L11-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RepIsoOfSimpleOfCentralIdempotentEq.lean#L11-L55

import Definitions.hex_69.hex_67.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoeffZeroNeOfMonicIrr
import Definitions.hex_3a.hex_4f.Def_Formalism_PadicSubsetSums_CentralIdempotents_HCDisjointO
import Definitions.hex_8c.hex_ef.Def_Formalism_PadicSubsetSums_CentralIdempotents_GaloisConjCentralIdempotent
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Definitions.hex_ea.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RepIsoOfSimpleOfCentralIdempotentEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IrreducibleCountingLemmas.TYPES Formalism.L2.NT
open Polynomial CategoryTheory
open GlobalTheory GlobalTheory.SerOSys

theorem GlobalTheory.SerOSys.repIso_of_zIdem_eq_of_simple {Γ : Type} [Group Γ] [Fintype Γ] (τ τ' : FDRep ℂ Γ)
    (h : Simple τ) (h' : Simple τ') (he : zIdem τ = zIdem τ') : RepIso τ.ρ τ'.ρ := by sorry
