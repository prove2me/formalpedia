-- Prove2me | Theorems.hex_24.hex_36.Thm_GlobalTheory_Cyc_FirstLevel_norm_term
-- name    : GlobalTheory.Cyc.FirstLevel.norm_term
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:01:31.254194+00:00
-- url     : https://prove2.me/theorems/2436b85b-9433-5f32-b081-12ffc51e202d
-- title:
--   First Level: norm term
-- statement:
--   The First Level construction uses the norm term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegersLevelOneEqSumZetaPow.lean#L32-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegersLevelOneEqSumZetaPow.lean#L32-L47

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_f0.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersEqSumZetaPow
import Definitions.hex_bf.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormEqZpowOfMemMaxUnramifiedSubfield
import Definitions.hex_0a.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPrimitiveRootPrimePowSubOnePadicComplex
import Definitions.hex_a8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersLevelOneEqSumZetaPow
import Theorems.hex_29.hex_96.Thm_GlobalTheory_Cyc_IntBasis_norm_term

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.ExpImage
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.FirstLevel
open Polynomial GlobalTheory.Cyc.IntBasis
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Cyc.FirstLevel.norm_term (K : FinExt l) (ζ : Om l) (hζ : IsPrimitiveRoot ζ l)
    (z : Om l) (hz : z ∈ K0 K) (h0 : z ≠ 0) :
    ∃ n : ℤ, ‖z‖ = (l : ℝ) ^ n ∧ ∀ a : ℕ, ‖z * (ζ - 1) ^ a‖ =
        (l : ℝ) ^ (((n * (l - 1) - a : ℤ) : ℝ) / ((l : ℝ) - 1)) := by sorry
