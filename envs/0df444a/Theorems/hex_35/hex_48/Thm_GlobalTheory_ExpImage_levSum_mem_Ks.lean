-- Prove2me | Theorems.hex_35.hex_48.Thm_GlobalTheory_ExpImage_levSum_mem_Ks
-- name    : GlobalTheory.ExpImage.levSum_mem_Ks
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:05:25.925735+00:00
-- url     : https://prove2.me/theorems/3548bfe1-73e0-541c-8a7a-01a0ee89dbd5
-- title:
--   Exp Image: lev Sum mem Ks
-- statement:
--   The Exp Image construction uses the lev Sum mem Ks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DualExpTeichmullerPowerSumFormula.lean#L46-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DualExpTeichmullerPowerSumFormula.lean#L46-L56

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

theorem GlobalTheory.ExpImage.levSum_mem_Ks {l : ℕ} [Fact l.Prime] (P : LocPrime l) (K : FinExt l) (s j : ℕ) {ι : Type}
    (T : Finset ι) (c : ι → ↥(K0 K)) (m : ι → ℕ) (d : ↥(K0 K)) :
    levSum P K s j T c m d ∈ Ks K s := by sorry
