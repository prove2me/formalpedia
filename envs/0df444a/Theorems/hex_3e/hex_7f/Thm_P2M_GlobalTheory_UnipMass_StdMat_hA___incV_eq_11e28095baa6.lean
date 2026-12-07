-- Prove2me | Theorems.hex_3e.hex_7f.Thm_P2M_GlobalTheory_UnipMass_StdMat_hA___incV_eq_11e28095baa6
-- name    : P2M_GlobalTheory_UnipMass_StdMat_hA___incV_eq_11e28095baa6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T00:48:24.11286+00:00
-- url     : https://prove2.me/theorems/3e7fae1a-c09d-5e0a-9d83-50548e5292d9
-- title:
--   P2 M Global Theory Unip Mass Std Mat h A   inc V eq 11e28095baa6: P2 M Global Theory Unip Mass Std Mat h A   inc V eq 11e28095baa6
-- statement:
--   The P2 M Global Theory Unip Mass Std Mat h A   inc V eq 11e28095baa6 construction uses the P2 M Global Theory Unip Mass Std Mat h A   inc V eq 11e28095baa6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPairDecomposition.lean#L77-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPairDecomposition.lean#L77-L88

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NmatMulVec
import Definitions.hex_b8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPairDecomposition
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnipMass
noncomputable section
open GlobalTheory GlobalTheory.UnipMass GlobalTheory.UnipMass.StdMat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_UnipMass_StdMat_hA___incV_eq_11e28095baa6 (σ : E →ₐ[F] E) {d d₁ : ℕ} (J : Matrix (Fin d) (Fin d) E) (ι : Matrix (Fin d) (Fin d₁) E)
    (w : Fin d → E) (h : ∀ u, form σ J (ι *ᵥ u) w = 0) (z : Fin d₁ → AE F E) :
    hA σ J (incM F ι *ᵥ z) (incV F w) = 0 := by sorry

alias «GlobalTheory».«UnipMass».«StdMat».«hA_ι_incV_eq» := P2M_GlobalTheory_UnipMass_StdMat_hA___incV_eq_11e28095baa6
