-- Prove2me | Theorems.hex_3c.hex_73.Thm_GlobalTheory_CTInv_ct_mul_left_unip
-- name    : GlobalTheory.CTInv.ct_mul_left_unip
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T23:01:13.404499+00:00
-- url     : https://prove2.me/theorems/3c739fa1-96dd-54b2-98b3-b4dbb01df578
-- title:
--   CTInv: ct mul left unip
-- statement:
--   The CTInv construction uses the ct mul left unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CtMulLeftUnip.lean#L14-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CtMulLeftUnip.lean#L14-L47

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CtMulLeftUnip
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
noncomputable section
open GlobalTheory GlobalTheory.CTInv
set_option synthInstance.maxHeartbeats 400000

theorem GlobalTheory.CTInv.ct_mul_left_unip : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (d d₁ : ℕ) (W : Spc F E d)
    (H' : Plane E d d₁) (f c : UA σ W.J → ℂ), IsCT H' f c →
    (∃ (μ : Measure (unip σ W H')) (𝓕 : Set (unip σ W H')), μ.IsHaarMeasure ∧
      IsFundamentalDomain ((ratU σ W.J).subgroupOf (unip σ W H')) 𝓕 μ ∧ μ 𝓕 = 1) →
    ∀ n ∈ unip σ W H', ∀ h, c (n * h) = c h := by sorry
