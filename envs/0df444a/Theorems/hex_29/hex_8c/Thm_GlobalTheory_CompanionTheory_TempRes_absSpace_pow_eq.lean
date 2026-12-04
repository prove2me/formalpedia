-- Prove2me | Theorems.hex_29.hex_8c.Thm_GlobalTheory_CompanionTheory_TempRes_absSpace_pow_eq
-- name    : GlobalTheory.CompanionTheory.TempRes.absSpace_pow_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:34:53.24948+00:00
-- url     : https://prove2.me/theorems/298c132e-37bc-5a6a-b4b3-f1c0a2ad56b1
-- title:
--   Temp Res: abs Space pow eq
-- statement:
--   The Temp Res construction uses the abs Space pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TemperedRestriction.lean#L32-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TemperedRestriction.lean#L32-L56

import Mathlib
import Definitions.hex_d9.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_TemperednessTransfer
import Definitions.hex_39.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedRestriction
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem GlobalTheory.CompanionTheory.TempRes.absSpace_pow_eq {f : End ℂ V} (hf : f.IsSemisimple) {t : ℝ} (ht : 0 ≤ t) {M : ℕ} (hM : M ≠ 0) :
    absSpace (f ^ M) (t ^ M) = absSpace f t := by sorry
