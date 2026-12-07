-- Prove2me | Theorems.hex_1d.hex_0e.Thm_GlobalTheory_ValGroupKprime_norm_pow_field
-- name    : GlobalTheory.ValGroupKprime.norm_pow_field
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:16:51.331478+00:00
-- url     : https://prove2.me/theorems/1d0e36a7-b152-5995-96e5-3045eb3948ef
-- title:
--   Val Group Kprime: norm pow field
-- statement:
--   The Val Group Kprime construction uses the norm pow field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormPowRamifiedUniformizerFieldZpow.lean#L31-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormPowRamifiedUniformizerFieldZpow.lean#L31-L119

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_5a.hex_07.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedKur
import Definitions.hex_cf.hex_23.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModLocB
import Definitions.hex_60.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPowRamifiedUniformizerFieldZpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
open GlobalTheory GlobalTheory.ValGroupKprime

theorem GlobalTheory.ValGroupKprime.norm_pow_field (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (ϖ : PiSys l e)
    (y : Om l) (hy : y ∈ (ϖ.field a).1) (h0 : y ≠ 0) : ∃ j : ℤ, ‖y‖ ^ e = (l : ℝ) ^ j := by sorry
