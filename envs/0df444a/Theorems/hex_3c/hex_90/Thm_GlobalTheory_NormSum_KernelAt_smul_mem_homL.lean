-- Prove2me | Theorems.hex_3c.hex_90.Thm_GlobalTheory_NormSum_KernelAt_smul_mem_homL
-- name    : GlobalTheory.NormSum.KernelAt.smul_mem_homL
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:01:27.413557+00:00
-- url     : https://prove2.me/theorems/3c90952f-5bb7-5a53-b6d1-af8629c52967
-- title:
--   Kernel At: smul mem hom L
-- statement:
--   The Kernel At construction uses the smul mem hom L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KernelAtPrimeEqSumTorsionTranslates.lean#L40-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KernelAtPrimeEqSumTorsionTranslates.lean#L40-L55

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_8f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLineStatement
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairTestVectorExpansionStatement
import Definitions.hex_a8.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelAtPrimeEqSumTorsionTranslates
import Theorems.hex_c7.hex_68.Thm_GlobalTheory_NormSum_MovedLattice_smul_mem_homL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.KernelAt

theorem GlobalTheory.NormSum.KernelAt.smul_mem_homL {D : D7} {N N' : ℕ} {L L₁ : Submodule (𝓞 D.host.E) (Fin N → D.host.E)}
    {L' L₁' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)} {s s' : ℕ}
    (h : ∀ x ∈ L, (s : D.host.E) • x ∈ L₁) (h' : ∀ x ∈ L₁', (s' : D.host.E) • x ∈ L') :
    ∀ A ∈ homL D L₁ L₁', (s' * s) • A ∈ homL D L L' := by sorry
