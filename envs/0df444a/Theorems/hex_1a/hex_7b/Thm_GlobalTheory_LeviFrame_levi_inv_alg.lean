-- Prove2me | Theorems.hex_1a.hex_7b.Thm_GlobalTheory_LeviFrame_levi_inv_alg
-- name    : GlobalTheory.LeviFrame.levi_inv_alg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T00:45:56.909176+00:00
-- url     : https://prove2.me/theorems/1a7baeae-5f61-5a61-b9bf-ab9bfae1e238
-- title:
--   Levi Frame: levi inv alg
-- statement:
--   The Levi Frame construction uses the levi inv alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLeviElementSmallUnitary.lean#L44-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLeviElementSmallUnitary.lean#L44-L57

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a4.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameDualGram
import Definitions.hex_66.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementSmallUnitary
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
open GlobalTheory GlobalTheory.LeviFrame

theorem GlobalTheory.LeviFrame.levi_inv_alg {R : Type} [CommRing R] {d d₁ : ℕ} (I : Matrix (Fin d) (Fin d₁) R) (P : Matrix (Fin d₁) (Fin d) R)
    (H K : Matrix (Fin d₁) (Fin d₁) R) (hPI : P * I = 1) (hHK : H * K = 1) :
    (1 + I * ((H - 1) * P)) * (1 + I * ((K - 1) * P)) = 1 := by sorry
