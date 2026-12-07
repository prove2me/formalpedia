-- Prove2me | Theorems.hex_14.hex_5d.Thm_GlobalTheory_FockLieQuad_comb
-- name    : GlobalTheory.FockLieQuad.comb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T21:07:17.828481+00:00
-- url     : https://prove2.me/theorems/145dded5-4ad5-5be4-96da-56de3a85e8f8
-- title:
--   Fock Lie Quad: comb
-- statement:
--   The Fock Lie Quad construction uses the comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockOperatorActsByNoncompactQuadraticOps.lean#L53-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockOperatorActsByNoncompactQuadraticOps.lean#L53-L79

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
variable {W : Type} [AddCommGroup W] [Module ℂ W] (φ : ℂ →+* ℂ)
variable {m n pS pT : ℕ} {YS : Matrix (Fin n) (Fin n) ℂ} {YT : Matrix (Fin m) (Fin m) ℂ}

theorem GlobalTheory.FockLieQuad.comb (hS : IsPMat pS YS) (hT : IsPMat pT YT) (V : Fin m → Fin n → W) (i₀ : Fin m) (c₀ : Fin n) :
    (∑ c : Fin n, ∑ i : Fin m, ∑ i' : Fin m, if (i.val < pT ↔ c.val < pS) ∧ ¬ (i'.val < pT ↔ c.val < pS) then
      φ (YT i i') • ((if (i₀, c₀) = (i, c) then V i' c else 0) + (if (i₀, c₀) = (i', c) then V i c else 0)) else 0) +
    (∑ i : Fin m, ∑ d : Fin n, ∑ c : Fin n, if (i.val < pT ↔ d.val < pS) ∧ ¬ (i.val < pT ↔ c.val < pS) then
      φ (-(YS c d)) • ((if (i₀, c₀) = (i, d) then V i c else 0) + (if (i₀, c₀) = (i, c) then V i d else 0)) else 0) =
    ∑ i, ∑ d, φ (lin pS pT (act YS YT (single i₀ c₀ 1)) i d) • V i d := by sorry
