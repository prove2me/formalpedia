-- Prove2me | Theorems.hex_34.hex_a7.Thm_GlobalTheory_FockLieQuad_cplxO_conj
-- name    : GlobalTheory.FockLieQuad.cplxO_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:39:19.267126+00:00
-- url     : https://prove2.me/theorems/34a7ac02-77e1-5755-a57d-61bd7bfab7a9
-- title:
--   Fock Lie Quad: cplx O conj
-- statement:
--   The Fock Lie Quad construction uses the cplx O conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockOperatorActsByNoncompactQuadraticOps.lean#L399-L410
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockOperatorActsByNoncompactQuadraticOps.lean#L399-L410

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_44.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureTensorOInjective
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_be.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaInnerProductHermitianStatement
import Definitions.hex_3a.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtHeisenbergMatrixCoeffRealLineSkewStatement
import Definitions.hex_d9.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockOperatorActsByNoncompactQuadraticOps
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
open GlobalTheory.FockIndep GlobalTheory.OrientedHeis

theorem GlobalTheory.FockLieQuad.cplxO_conj {m n p p' : ℕ} {G s B : Matrix (Fin n) (Fin n) ℂ} {G' s' B' : Matrix (Fin m) (Fin m) ℂ}
    (h : IsONBasis G s B p) (h' : IsONBasis G' s' B' p') (N : Matrix (Fin m) (Fin n) ℂ) :
    cplxO s s' (B' * N * B⁻¹) = B' * cplx p p' N * B⁻¹ := by sorry
