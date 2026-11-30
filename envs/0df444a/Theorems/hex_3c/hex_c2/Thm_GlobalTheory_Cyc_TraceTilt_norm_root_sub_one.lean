-- Prove2me | Theorems.hex_3c.hex_c2.Thm_GlobalTheory_Cyc_TraceTilt_norm_root_sub_one
-- name    : GlobalTheory.Cyc.TraceTilt.norm_root_sub_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T19:02:34.735378+00:00
-- url     : https://prove2.me/theorems/3cc2096a-78bc-5311-bb02-07606344b973
-- title:
--   Trace Tilt: norm root sub one
-- statement:
--   The Trace Tilt construction uses the norm root sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormRootSubOneLt.lean#L150-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormRootSubOneLt.lean#L150-L164

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_0a.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPrimitiveRootPrimePowSubOnePadicComplex
import Definitions.hex_1f.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTowerTraceAlmostSurjectiveStatement
import Definitions.hex_4e.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumTranslateEq
import Definitions.hex_e5.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsLast
import Definitions.hex_4b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormRootSubOneLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.TraceTilt
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Cyc.TraceTilt.norm_root_sub_one (k : ℕ) (ζ : Om l) (hζ : IsPrimitiveRoot ζ (l ^ (k + 1))) :
    ‖ζ - 1‖ ^ (l ^ k * (l - 1)) = (l : ℝ)⁻¹ := by sorry
