-- Prove2me | solution 1 for GlobalTheory.SemicharTrace.hRat_frames
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:57:32.274261+00:00
-- url     : https://prove2.me/submissions/e41e5d02-053d-41a8-ac95-f5f21da9d829

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_56.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrPt
import Definitions.hex_0e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ApplyAddInfRat
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_ef.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharFinitePartRationalEqExpTraceStatement
import Definitions.hex_7d.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockJetGaussianEntireOriginGridFrames
import Definitions.hex_3d.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CmBaseFieldIntegersAndCurveIdealFacts
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_ab.hex_13.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasSign
import Definitions.hex_84.hex_5d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfTrace
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_47.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusSemicharacterEqNegOnePowTraceExponent
import Theorems.hex_95.hex_14.Thm_GlobalTheory_SemicharTrace_cT_eq
import Theorems.hex_e4.hex_75.Thm_GlobalTheory_SemicharTrace_hRat_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SemicharTrace
open Formalism.MainNotions.TaylorLogMetric
variable {D : D7}
theorem solution (S T : HSp D) (B : GL (Fin S.rank) D.host.E) (B' : GL (Fin T.rank) D.host.E)
    (hB : Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) B.1 * S.gram * B.1 = 1)
    (hB' : Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) B'.1 * T.gram * B'.1 = 1)
    (M : Matrix (Fin T.rank) (Fin S.rank) D.host.E) :
    GlobalTheory.LatVac.hRat S T (B'.1 * M * (B⁻¹ : GL (Fin S.rank) D.host.E).1)
      (B'.1 * M * (B⁻¹ : GL (Fin S.rank) D.host.E).1) = Matrix.trace (Mᴴ * M) := by
  rw [cT_eq] at hB hB'
  rw [hRat_eq]
  set Bi := (B⁻¹ : GL (Fin S.rank) D.host.E).1 with hBi_def
  have hBi : Bi * B.1 = 1 := by rw [hBi_def, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hSi : S.gram⁻¹ = B.1 * B.1ᴴ := by
    have h1 : B.1 * (B.1ᴴ * S.gram) = 1 := mul_eq_one_comm.1 hB
    have h2 : (B.1 * B.1ᴴ) * S.gram = 1 := by rw [Matrix.mul_assoc]; exact h1
    exact Matrix.inv_eq_left_inv h2
  have hBB : B.1ᴴ * Biᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hBi, Matrix.conjTranspose_one]
  calc Matrix.trace (S.gram⁻¹ * (B'.1 * M * Bi)ᴴ * T.gram * (B'.1 * M * Bi))
      = Matrix.trace (B.1 * ((B.1ᴴ * Biᴴ) * (Mᴴ * ((B'.1ᴴ * T.gram * B'.1) * (M * Bi))))) := by
        rw [hSi]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = Matrix.trace (B.1 * (Mᴴ * (M * Bi))) := by rw [hBB, hB', Matrix.one_mul, Matrix.one_mul]
    _ = Matrix.trace ((Mᴴ * M * Bi) * B.1) := by
        rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    _ = Matrix.trace (Mᴴ * M) := by rw [Matrix.mul_assoc, hBi, Matrix.mul_one]
