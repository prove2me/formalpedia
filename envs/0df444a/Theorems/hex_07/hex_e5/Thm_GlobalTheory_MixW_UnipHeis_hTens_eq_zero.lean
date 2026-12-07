-- Prove2me | Theorems.hex_07.hex_e5.Thm_GlobalTheory_MixW_UnipHeis_hTens_eq_zero
-- name    : GlobalTheory.MixW.UnipHeis.hTens_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:49:30.996943+00:00
-- url     : https://prove2.me/theorems/07e5ef42-ce9f-5e33-9a64-c0708e19458c
-- title:
--   Unip Heis: h Tens eq zero
-- statement:
--   The Unip Heis construction uses the h Tens eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HTensEqZero.lean#L36-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HTensEqZero.lean#L36-L62

import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_46.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HTensEqZero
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.MixW GlobalTheory.MixW.UnipHeis
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.MixW.UnipHeis.hTens_eq_zero {n d d₁ : ℕ} (JX : Matrix (Fin n) (Fin n) E) (JW : Matrix (Fin d) (Fin d) E)
    (ι : Matrix (Fin d) (Fin d₁) E) (x : Fin d → E) (hor : ∀ u, form σ JW (ι *ᵥ u) x = 0)
    (z : Matrix (Fin n) (Fin d₁) (AE F E)) (q : Fin n → AE F E) :
    hTens (cA σ) (incM F JX) (incM F JW) (z * (incM F ι)ᵀ) (Matrix.vecMulVec q (incV F x)) = 0 := by sorry
