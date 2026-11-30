-- Prove2me | Theorems.hex_0c.hex_13.Thm_GlobalTheory_EulerCharH1_eq_of_bounds
-- name    : GlobalTheory.EulerCharH1.eq_of_bounds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:05:50.109339+00:00
-- url     : https://prove2.me/theorems/0c13a603-7d9c-5a99-8eca-b5fc7932322e
-- title:
--   Euler Char H1: eq of bounds
-- statement:
--   The Euler Char H1 construction uses the eq of bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinrankH1DualPair.lean#L90-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinrankH1DualPair.lean#L90-L121

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_2d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMutuallyDualStableLatticesStatement
import Definitions.hex_39.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1LatticeIndexGrowthStatement
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GrowthGaloisInvariantsModPrimePowerLatticeStatement
import Definitions.hex_30.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1ReductionIndexBoundDualStatement
import Definitions.hex_54.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1LatticeRankGrowthStatement
import Definitions.hex_3a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteH1PeriodDatumStatement
import Definitions.hex_21.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefficientRingIntegersCompactAdicPropertiesStatement
import Definitions.hex_65.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankH1DualPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.EulerCharH1

theorem GlobalTheory.EulerCharH1.eq_of_bounds {q a h0 h0' d C1 C2 C3 C4 : ℕ} (X Y H H' : ℕ → ℕ) (hq : 2 ≤ q)
    (hX : ∀ r, q ^ (r * a) ≤ X r ∧ X r ≤ C1 * q ^ (r * a))
    (hY : ∀ r, X r ≤ Y r ∧ Y r ≤ C2 * X r)
    (hE : ∀ r, Y r = H r * H' r * q ^ (r * d))
    (hH : ∀ r, q ^ (r * h0) ≤ H r ∧ H r ≤ C3 * q ^ (r * h0))
    (hH' : ∀ r, q ^ (r * h0') ≤ H' r ∧ H' r ≤ C4 * q ^ (r * h0')) :
    a = h0 + h0' + d := by sorry
