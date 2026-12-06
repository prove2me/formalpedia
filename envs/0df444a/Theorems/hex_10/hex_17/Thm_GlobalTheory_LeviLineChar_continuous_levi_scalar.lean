-- Prove2me | Theorems.hex_10.hex_17.Thm_GlobalTheory_LeviLineChar_continuous_levi_scalar
-- name    : GlobalTheory.LeviLineChar.continuous_levi_scalar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:59:34.638631+00:00
-- url     : https://prove2.me/theorems/10177942-eb64-576f-91d3-a16c0db748d6
-- title:
--   Levi Line Char: continuous levi scalar
-- statement:
--   The Levi Line Char construction uses the continuous levi scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeLineDerivativeExists.lean#L57-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeLineDerivativeExists.lean#L57-L84

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_d4.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParaSpan
import Definitions.hex_2d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeLineDerivativeExists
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.LeviLineChar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {d d₁ : ℕ}

theorem GlobalTheory.LeviLineChar.continuous_levi_scalar (W : Spc F E d) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (hx : H'.x ≠ 0)
    (γ : Multiplicative ℝ →* UA σ W.J) (hγ : Continuous γ) (γ₁ : Multiplicative ℝ →* UA σ W₁.J)
    (t : Multiplicative ℝ →* (AE F E)ˣ) (ht : ∀ s, IsLevi H' (t s) (γ₁ s) (γ s)) :
    Continuous fun s : ℝ => t (Multiplicative.ofAdd s) := by sorry
