-- Prove2me | Theorems.hex_28.hex_7f.Thm_GlobalTheory_ExpImage_exists_inv_pow_one_add
-- name    : GlobalTheory.ExpImage.exists_inv_pow_one_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:05:20.810254+00:00
-- url     : https://prove2.me/theorems/287f1095-0113-59bc-874d-77c13a8bedbf
-- title:
--   Exp Image: exists inv pow one add
-- statement:
--   The Exp Image construction uses the exists inv pow one add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DualExpTeichmullerPowerSumFormula.lean#L20-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DualExpTeichmullerPowerSumFormula.lean#L20-L39

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_6e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSolutionExpansionModFiltrationStatement
import Definitions.hex_e7.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExpStarOfLowTermsRemovedStatement
import Definitions.hex_91.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDeRhamElementOfCocycleRecursionStatement
import Definitions.hex_7e.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLiftsOfNormLeOneStatement
import Definitions.hex_2f.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfCocycleSolutionTeichmullerEpsilonRootPowStatement
import Definitions.hex_47.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualExpTeichmullerPowerSumFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExpImage
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.ExpImage

theorem GlobalTheory.ExpImage.exists_inv_pow_one_add {l : ℕ} [Fact l.Prime] {s : ℕ} (hs : 1 ≤ s) (e : ℕ) (u : ℚ_[l]ˣ)
    (hu : (u : ℚ_[l]) = ((1 + l ^ s : ℕ) : ℚ_[l])) :
    ∃ U : ℤ_[l], (U : ℚ_[l]) = ((u ^ (-(e : ℤ)) : ℚ_[l]ˣ) : ℚ_[l]) ∧ (l : ℤ_[l]) ^ s ∣ U - 1 := by sorry
