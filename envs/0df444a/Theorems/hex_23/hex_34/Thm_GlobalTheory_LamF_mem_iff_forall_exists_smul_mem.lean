-- Prove2me | Theorems.hex_23.hex_34.Thm_GlobalTheory_LamF_mem_iff_forall_exists_smul_mem
-- name    : GlobalTheory.LamF.mem_iff_forall_exists_smul_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:24:59.842549+00:00
-- url     : https://prove2.me/theorems/2334457c-1dae-532c-8320-ea75f7deae38
-- title:
--   Lam F: mem iff forall exists smul mem
-- statement:
--   The Lam F construction uses the mem iff forall exists smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ValuationLeIffExistsSmulMem.lean#L51-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ValuationLeIffExistsSmulMem.lean#L51-L66

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_LamLetters
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_21.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ValuationLeIffExistsSmulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.LamCM WithZero
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.LamF
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.LamF.mem_iff_forall_exists_smul_mem {V : Type} [AddCommGroup V] [Module (𝓞 K) V]
    (Λ : Submodule (𝓞 K) V) (z : V) :
    z ∈ Λ ↔ ∀ p : HeightOneSpectrum (𝓞 K), ∃ s : 𝓞 K, s ∉ p.asIdeal ∧ s • z ∈ Λ := by sorry
