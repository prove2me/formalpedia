-- Prove2me | Theorems.hex_32.hex_07.Thm_GlobalTheory_T_ideal_norm_weighted_count_bound
-- name    : GlobalTheory.T.ideal_norm_weighted_count_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:12:11.858247+00:00
-- url     : https://prove2.me/theorems/320715d4-e351-530c-9034-14bdb589360e
-- title:
--   T: ideal norm weighted count bound
-- statement:
--   The T construction uses the ideal norm weighted count bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealNormWeightedCountBoundStatement.lean#L15-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealNormWeightedCountBoundStatement.lean#L15-L24

import Mathlib
import Definitions.hex_de.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealNormWeightedCountBound
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_73.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealNormWeightedCountBoundStatement
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ideal_norm_weighted_count_bound : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
    IsCMExt F E σ → ∀ I₀ : FractionalIdeal (nonZeroDivisors (𝓞 E)) E, I₀ ≠ 0 →
    ∀ B : InfinitePlace F → ℝ, (∀ w, 0 < B w) → ∀ s : ℝ, 2 < s → ∀ δ : ℝ, 0 < δ → ∃ C : ℝ,
      ∀ (I : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) (A : InfinitePlace F → ℝ), (∀ w, 0 ≤ A w) →
        δ ≤ (FractionalIdeal.absNorm I : ℝ) * ∏ w, A w →
        ∑' c : {c : E // c ≠ 0}, ENNReal.ofReal (((FractionalIdeal.absNorm
            (I ⊓ FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 E)) (c : E)⁻¹ * I₀) : ℝ) *
            ∏ w, (A w + ‖Algebra.norm w.Completion (inclR (F := F) w.Completion (c : E))‖ * B w)) ^ (-s)) ≤
          ENNReal.ofReal C * ENNReal.ofReal (((FractionalIdeal.absNorm I : ℝ) * ∏ w, A w) ^ (1 - s)) := by sorry
