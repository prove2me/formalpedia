-- Prove2me | solution 1 for GlobalTheory.AdjLocIt.conj_trace_of_lie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:02:22.376966+00:00
-- url     : https://prove2.me/submissions/ef04c2a0-5989-4881-8088-7bbefb00de9c

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_a9.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockSignTransposeExchangesLocalGlActionsStatement
import Definitions.hex_af.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesModelUnitaryIrreducibleOrthonormal
import Definitions.hex_18.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_GvPairOfOrbitDerivCont
import Definitions.hex_64.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SmoothVectorsOfLieClosedFamilyStatement
import Definitions.hex_8a.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalFockIntertwinerAdjointExchangedPair
import Theorems.hex_07.hex_21.Thm_GlobalTheory_PlaceModel_IsBichar_neg_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.PairLift GlobalTheory.Chain.RealIt
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdjLocIt
namespace GlobalTheory.AdjLocIt
theorem _root_.solution {n : ℕ} {G X : Matrix (Fin n) (Fin n) ℂ} (hG : G.det ≠ 0) (hX : Xᴴ * G + G * X = 0) :
    starRingEnd ℂ X.trace = -X.trace := by
  have hu : IsUnit G.det := isUnit_iff_ne_zero.2 hG
  have e : Xᴴ = -(G * X) * G⁻¹ := by
    have h1 : Xᴴ * G = -(G * X) := eq_neg_of_add_eq_zero_left hX
    rw [← h1, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
  rw [starRingEnd_apply, ← Matrix.trace_conjTranspose, e, Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc,
    Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
end GlobalTheory.AdjLocIt
