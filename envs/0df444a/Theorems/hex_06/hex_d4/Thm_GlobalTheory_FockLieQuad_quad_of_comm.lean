-- Prove2me | Theorems.hex_06.hex_d4.Thm_GlobalTheory_FockLieQuad_quad_of_comm
-- name    : GlobalTheory.FockLieQuad.quad_of_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:34:46.202833+00:00
-- url     : https://prove2.me/theorems/06d4e88e-2308-5a66-b211-0b963c2fbde1
-- title:
--   Fock Lie Quad: quad of comm
-- statement:
--   The Fock Lie Quad construction uses the quad of comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockOperatorActsByNoncompactQuadraticOps.lean#L242-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockOperatorActsByNoncompactQuadraticOps.lean#L242-L302

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_44.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureTensorOInjective
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_be.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaInnerProductHermitianStatement
import Definitions.hex_3a.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtHeisenbergMatrixCoeffRealLineSkewStatement
import Definitions.hex_d9.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockOperatorActsByNoncompactQuadraticOps
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FockLieQuad
open Complex MvPolynomial
open scoped ComplexConjugate
variable {M : Type} [AddCommGroup M] [Module ℂ M] {m n : ℕ}
variable {pS pT : ℕ} {YS : Matrix (Fin n) (Fin n) ℂ} {YT : Matrix (Fin m) (Fin m) ℂ}
variable {D : D7} {pS pT : D.what₂.Tau → ℕ} {τ : D.what₂.Tau}
  {d : D.what₂.Tau → Matrix (Fin m) (Fin n) ℂ →+ Module.End ℂ M} {c : D.what₂.Tau → ℂ} {G : Module.End ℂ M}
  {E : MvPolynomial (FVar D m n) ℂ →ₗ[ℂ] M}

theorem GlobalTheory.FockLieQuad.quad_of_comm (hS : IsPMat (pS τ) YS) (hT : IsPMat (pT τ) YT)
    (hd : ∀ ρ (t : ℝ) z, d ρ ((t : ℂ) • z) = (t : ℂ) • d ρ z) (hc : ∀ ρ, c ρ ≠ 0)
    (hG : ∀ N g, G (d τ N g) = d τ N (G g) + d τ (act YS YT N) g)
    (hG' : ∀ ρ, ρ ≠ τ → ∀ N g, G (d ρ N g) = d ρ N (G g))
    (hX : ∀ k Q, E (X k * Q) = c k.1 • cre (pS k.1) (pT k.1) (d k.1) (single k.2.1 k.2.2 1) (E Q))
    (hb : ∀ k Q, E (pderiv k Q) = (-c k.1) • ann (pS k.1) (pT k.1) (d k.1) (single k.2.1 k.2.2 1) (E Q)) :
    (∀ ρ N, ann (pS ρ) (pT ρ) (d ρ) N (G (E 1) - E (fockP τ (pS τ) (pT τ) YS YT 1)) = 0) ∧
    (G (E 1) = E (fockP τ (pS τ) (pT τ) YS YT 1) → ∀ P, G (E P) = E (fockP τ (pS τ) (pT τ) YS YT P)) := by sorry
