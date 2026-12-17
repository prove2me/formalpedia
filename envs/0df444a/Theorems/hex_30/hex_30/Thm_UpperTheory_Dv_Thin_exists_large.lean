-- Prove2me | Theorems.hex_30.hex_30.Thm_UpperTheory_Dv_Thin_exists_large
-- name    : UpperTheory.Dv.Thin.exists_large
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:14:04.43996+00:00
-- url     : https://prove2.me/theorems/30300465-407b-577c-9193-a9e0d7740e2c
-- title:
--   Thin: exists large
-- statement:
--   The Thin construction uses the exists large property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ThinCore.lean#L107-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ThinCore.lean#L107-L130

import Mathlib
import Definitions.hex_8d.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPhiHatIndPhi
import Definitions.hex_3f.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaRulesExistAndCusp
import Definitions.hex_5b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaGeneratorPointwiseBoundOrthonormalFrame
import Definitions.hex_a9.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IntegralityBoundOfFamilyContainingScaledThetaRul
import Definitions.hex_c0.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsBlockProductMemIntegralHarmonic
import Definitions.hex_97.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumLeFinsumOfSurjectsOntoFinset
import Definitions.hex_0d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsIsNabUncond
import Definitions.hex_8f.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostSize
import Definitions.hex_a0.hex_1f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ContDiffAtOfDiff
import Definitions.hex_26.hex_b0.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ThinCore
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_df.hex_a4.Thm_GlobalTheory_BigTop_PtAt_Realised_sp
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.LevGeo GlobalTheory.RawThetaSup GlobalTheory.BlockTh
noncomputable section
open UpperTheory UpperTheory.Dv UpperTheory.Dv.Thin
variable {D : D7} {j : ℕ} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ D.R.r}
  {dict : ∀ σ : c.F →+* ℂ, GA D (D.sp.W j) → Σ k, Frame ((U σ).X k).Ψ D.R.r}

theorem UpperTheory.Dv.Thin.exists_large {ι : Type} [Fintype ι] [Nonempty ι] (u : ι → ℝ) (hu : ∀ q, 0 ≤ u q) {M A : ℝ} {d N : ℕ} (hM : 1 ≤ M)
    (hN : (Fintype.card ι : ℝ) = M ^ N) (hS : 0 < M ^ d * ∑ q, u q ^ 2)
    (h : -Real.log (Real.sqrt (M ^ d * ∑ q, u q ^ 2)) ≤ A) :
    ∃ q, Real.exp (-(A + (d + N) * Real.log M)) ≤ u q := by sorry
