-- Prove2me | solution 1 for GlobalTheory.ThKCentreSmall.isSm_dop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:34:56.143576+00:00
-- url     : https://prove2.me/submissions/ca78af0e-d144-43a3-aafe-1ec18c2211b8

import Mathlib
import Definitions.hex_2b.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZfinOfThetaSub
import Definitions.hex_a3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralOperatorCommutesLineDerivativeStatement
import Definitions.hex_d1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealmapsIsomorphism
import Definitions.hex_e1.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaVanishing
import Definitions.hex_e1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolDataThetaLinearStatement
import Definitions.hex_f2.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDatumActionOfPairStatement
import Definitions.hex_21.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDataCountableRankStatement
import Definitions.hex_37.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialThetaKernelSmooth
import Definitions.hex_71.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineCorrespondsToLineStatement
import Definitions.hex_5b.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizedDataTensorDecompositionStatement
import Definitions.hex_23.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDerivativeLineW
import Definitions.hex_8b.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDerivativeLineV
import Definitions.hex_2f.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralKInvariantStatement
import Definitions.hex_8b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryToGAdInfPointsStatement
import Definitions.hex_60.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineToGAdDerivativeStatement
import Definitions.hex_50.hex_ec.Def_Development_AutomorphicArithmetic_LocalEmbeddings_IterateDopSum
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem
import Theorems.hex_82.hex_ce.Thm_GlobalTheory_ThK_FiniteLevelDerivatives_dop_eq_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open GlobalTheory.WeakHolFamily GlobalTheory.ThK.FiniteLevelDerivatives
noncomputable section
open GlobalTheory GlobalTheory.ThKCentreSmall
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.ThKCentreSmall
theorem _root_.solution {z : List (ℝ → GAd σ J) →₀ ℂ} (hz : ∀ l ∈ z.support, ∀ γ ∈ l, IsRealLine σ J γ) {f : GAd σ J → ℂ}
    (hf : IsSm σ J f) : IsSm σ J (dop z f) := by
  rw [dop_eq_sum]
  exact (smSub σ J).sum_mem fun l hl => (smSub σ J).smul_mem _ (smoothLines_foldr (J := J) hf l (hz l hl))
end GlobalTheory.ThKCentreSmall
