-- Prove2me | Theorems.hex_0c.hex_ce.Thm_P2M_GlobalTheory_IsoLineCT_gen_iff__a536842827a8
-- name    : P2M_GlobalTheory_IsoLineCT_gen_iff__a536842827a8
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:23:02.494093+00:00
-- url     : https://prove2.me/theorems/0cce6592-d823-581a-9a1c-26baa0b1eedd
-- title:
--   P2 M Global Theory Iso Line CT gen iff  a536842827a8: P2 M Global Theory Iso Line CT gen iff  a536842827a8
-- statement:
--   The P2 M Global Theory Iso Line CT gen iff  a536842827a8 construction uses the P2 M Global Theory Iso Line CT gen iff  a536842827a8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftMatchedPlaneTowerIntegral.lean#L136-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftMatchedPlaneTowerIntegral.lean#L136-L189

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPurelyImaginaryElement
import Definitions.hex_b3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermNDSmulSkewForm
import Definitions.hex_d4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentMemIffUnipotentRadical
import Definitions.hex_8d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSqFundamentalDomain
import Definitions.hex_e4.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftMatchedPlaneTowerIntegral
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
noncomputable section
open GlobalTheory GlobalTheory.IsoLineCT
open GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThKCtFin GlobalTheory.LeviPlane Formalism.UG GlobalTheory.UnipMem
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_IsoLineCT_gen_iff__a536842827a8 {σ : E →ₐ[F] E} (hσ : ∀ x, σ (σ x) = x) {c : E} (hc : c ≠ 0) {d d₁ : ℕ} {W : Spc F E d}
    {H' : Plane E d d₁} (hxx : fm (σ : E →+* E) W.J H'.x H'.x = 0) (hxy : fm (σ : E →+* E) W.J H'.x H'.y = 1)
    (hxι : ∀ w, fm (σ : E →+* E) W.J H'.x (H'.ι *ᵥ w) = 0)
    (hsplit : ∀ v : Fin d → E, ∃ (a t : E) (u : Fin d₁ → E), v = a • H'.x + H'.ι *ᵥ u + t • H'.y) (u : UA σ W.J) :
    (mat u *ᵥ incV F H'.x = incV F H'.x ∧
      ∀ z, ∃ a : AE F E, mat u *ᵥ (incM F H'.ι *ᵥ z) = incM F H'.ι *ᵥ z + a • incV F H'.x) ↔
    ((mat u - 1) * adMat F (Matrix.of fun i (_ : Fin 1) => H'.x i) = 0 ∧
      adMat F (cT (σ : E →+* E) (Matrix.of fun i (_ : Fin 1) => H'.x i) * (c • W.J.map σ)) * (mat u - 1) = 0 ∧
      ∀ x : Fin d → E, (cT (σ : E →+* E) (Matrix.of fun i (_ : Fin 1) => H'.x i) * (c • W.J.map σ)) *ᵥ x = 0 →
        ∃ a : Fin 1 → AE F E, (mat u - 1) *ᵥ incV F x = adMat F (Matrix.of fun i (_ : Fin 1) => H'.x i) *ᵥ a) := by sorry

alias «GlobalTheory».«IsoLineCT».«gen_iff'» := P2M_GlobalTheory_IsoLineCT_gen_iff__a536842827a8
