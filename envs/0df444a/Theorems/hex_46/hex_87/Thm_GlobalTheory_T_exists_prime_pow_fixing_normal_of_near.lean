-- Prove2me | Theorems.hex_46.hex_87.Thm_GlobalTheory_T_exists_prime_pow_fixing_normal_of_near
-- name    : GlobalTheory.T.exists_prime_pow_fixing_normal_of_near
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:17:29.495655+00:00
-- url     : https://prove2.me/theorems/46877efb-e412-5e82-9734-33362337c15c
-- title:
--   T: exists prime pow fixing normal of near
-- statement:
--   The T construction uses the exists prime pow fixing normal of near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPrimePowFixingNormalOfNearStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPrimePowFixingNormalOfNearStatement.lean#L12-L13

import Mathlib
import Definitions.hex_1f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimePowFixingNormalOfNear
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_53.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaCyclic
import Definitions.hex_85.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_ProdOneSubPrimitiveRoots
import Definitions.hex_94.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimePowFixingNormalOfNearStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_prime_pow_fixing_normal_of_near : ∀ (l : ℕ) [Fact l.Prime] (F : FinExt l), Normal ℚ_[l] ↥F.1 → ∀ g : GQ l, (∀ x ∈ F.1, x ≠ 0 → ‖g x - x‖ < ‖x‖) → ∃ s : ℕ, ∀ x ∈ F.1, (g ^ l ^ s) x = x := by sorry
