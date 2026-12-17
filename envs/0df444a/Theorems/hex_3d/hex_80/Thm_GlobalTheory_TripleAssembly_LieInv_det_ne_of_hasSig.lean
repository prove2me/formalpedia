-- Prove2me | Theorems.hex_3d.hex_80.Thm_GlobalTheory_TripleAssembly_LieInv_det_ne_of_hasSig
-- name    : GlobalTheory.TripleAssembly.LieInv.det_ne_of_hasSig
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:56:01.998188+00:00
-- url     : https://prove2.me/theorems/3d808a0e-d1e7-5850-85cb-dee380a671dc
-- title:
--   Lie Inv: det ne of has Sig
-- statement:
--   The Lie Inv construction uses the det ne of has Sig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SeesawWeilLocalFactorEq.lean#L38-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SeesawWeilLocalFactorEq.lean#L38-L49

import Mathlib
import Definitions.hex_3b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRtensOp
import Definitions.hex_93.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilModelProjectionFactorisation
import Definitions.hex_c9.hex_48.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaTransformDarbouxModelLinearInjective
import Definitions.hex_2e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DarbouxModelAlgebraicVectorsLeAdelicSchwartz
import Definitions.hex_e7.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilFactorizationStatement
import Definitions.hex_f2.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDatumActionOfPairStatement
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_bb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOneParamSubgroupTransposeGramLieAt
import Definitions.hex_d8.hex_90.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtThetaSumLineFirst
import Definitions.hex_d5.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilLocalFactorEq
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.TripleAssembly GlobalTheory.TripleAssembly.LieInv

theorem GlobalTheory.TripleAssembly.LieInv.det_ne_of_hasSig {n r s : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (h : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.HasSig M r s) : M.det ≠ 0 := by sorry
