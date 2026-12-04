-- Prove2me | Theorems.hex_30.hex_27.Thm_GlobalTheory_CompanionTheory_TempRes_mem_eigenspace_pow
-- name    : GlobalTheory.CompanionTheory.TempRes.mem_eigenspace_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:35:37.615009+00:00
-- url     : https://prove2.me/theorems/302750ac-956d-5f77-8a9f-ea5ab9470f9a
-- title:
--   Temp Res: mem eigenspace pow
-- statement:
--   The Temp Res construction uses the mem eigenspace pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TemperedRestriction.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TemperedRestriction.lean#L20-L25

import Mathlib
import Definitions.hex_d9.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_TemperednessTransfer
import Definitions.hex_39.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedRestriction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne Module
open PositivityTheory.Pf1.CLGD.DescRes LocalGlobalAboveLAlt
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TempRes
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem GlobalTheory.CompanionTheory.TempRes.mem_eigenspace_pow {f : End ℂ V} {α : ℂ} {v : V} (hv : v ∈ f.eigenspace α) (M : ℕ) :
    v ∈ (f ^ M).eigenspace (α ^ M) := by sorry
