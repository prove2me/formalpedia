-- Prove2me | solution 1 for GlobalTheory.LatPair.StabScal.trv_inv_smul
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T02:15:18.229715+00:00
-- url     : https://prove2.me/submissions/92ee9edf-e89b-4c22-9fd2-c54f184c941e

import Mathlib
import Definitions.hex_6f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormOneAtOne
import Definitions.hex_30.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalLatticeExistsScalarBoundAttainedStatement
import Definitions.hex_d8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TransvectionStableLocalLatticeShapeStatement
import Definitions.hex_4f.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TransvectionInvariantPairFunctionalResidueStatement
import Definitions.hex_6d.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NoTransvectionInvariantPairOnScaledKernelStatement
import Definitions.hex_65.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeResiduePairEqScalarOfSameStabilizer
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.Core.Rk GlobalTheory.Core.Mi
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (latV Moves MonoAt OrthAt PrimAt idAt intAt grpAt colMul Lat SplitPt GoodBF GluedCore IsSumFrame)
open GlobalTheory.SeeSaw (idV dI FI)
open ValuativeRel
open GlobalTheory.Core.Mi.LatMatch
open IsLocalRing
noncomputable section
open GlobalTheory GlobalTheory.LatPair GlobalTheory.LatPair.StabScal
variable {k : Type} [Field k] {n : Type} [Fintype n] [DecidableEq n]
theorem solution (b d : n) (t : k) (hbd : b ≠ d) (x : n → k) :
    (trv b d t hbd)⁻¹ • x = x + Pi.single b (-t * x d) := by
  show Matrix.transvection b d (-t) *ᵥ x = x + Pi.single b (-t * x d)
  ext i
  simp only [Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
  congr 1
  simp [Matrix.mulVec, dotProduct, Matrix.single_apply, Pi.single_apply]
  by_cases h : i = b
  · subst h; simp
  · simp [Ne.symm h, h]
