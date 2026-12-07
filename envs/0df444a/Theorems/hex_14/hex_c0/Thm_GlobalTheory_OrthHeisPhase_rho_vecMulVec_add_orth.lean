-- Prove2me | Theorems.hex_14.hex_c0.Thm_GlobalTheory_OrthHeisPhase_rho_vecMulVec_add_orth
-- name    : GlobalTheory.OrthHeisPhase.rho_vecMulVec_add_orth
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:52:47.00845+00:00
-- url     : https://prove2.me/theorems/14c0a37e-2965-53ba-91b2-81d310bdcb33
-- title:
--   Orth Heis Phase: rho vec Mul Vec add orth
-- statement:
--   The Orth Heis Phase construction uses the rho vec Mul Vec add orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxDoublingSchrodingerFormula.lean#L54-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxDoublingSchrodingerFormula.lean#L54-L70

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_7f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceLocalHeisenbergOperatorsLaw
import Definitions.hex_dc.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxDoublingSchrodingerFormula
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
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
open GlobalTheory GlobalTheory.OrthHeisPhase

theorem GlobalTheory.OrthHeisPhase.rho_vecMulVec_add_orth : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ)
    (X : Spc F E n) (W : Spc F E d) (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (i₀ i₁ : ℕ), H'.IsAdapted σ B W W₁ i₀ i₁ →
    ∀ (dd : Darboux (symp (cA σ) (-1) (incM F W.J) (dbl (incM F X.J))) ((Fin n × Fin d) ⊕ (Fin n × Fin d)))
      (ψ : AddChar (AF F) ℂ) (y : Fin n ⊕ Fin n → AE F E) (z : Matrix (Fin d₁) (Fin n ⊕ Fin n) (AE F E))
      (φ : ((Fin n × Fin d) ⊕ (Fin n × Fin d) → AF F) → ℂ),
      dd.rho ψ (Matrix.vecMulVec (incV F H'.x) y) (dd.rho ψ (incM F H'.ι * z) φ) =
        dd.rho ψ (Matrix.vecMulVec (incV F H'.x) y + incM F H'.ι * z) φ := by sorry
