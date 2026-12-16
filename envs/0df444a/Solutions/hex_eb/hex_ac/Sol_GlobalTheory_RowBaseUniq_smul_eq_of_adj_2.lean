-- Prove2me | solution 2 for GlobalTheory.RowBaseUniq.smul_eq_of_adj
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T11:24:05.414604+00:00
-- url     : https://prove2.me/submissions/af0d8474-9271-4100-9ceb-0b796344aae6

import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_dc.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RootOfUnityThetaTwist
import Definitions.hex_53.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RepresentationAtEveryPlace
import Definitions.hex_ae.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VacuumBasePointUniqueAllTuples
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RowBaseUniq
open GlobalTheory.RootEx GlobalTheory.RowRep
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
theorem _root_.solution {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n] {c : R} {A A' X X' G H : Matrix n n R}
    (h : A * (G * X) = G) (h' : A' * (G * X') = G) (hH : G * H = 1) (e : c • A = c • A') : c • X = c • X' := by
  have hHG : H * G = 1 := mul_eq_one_comm.1 hH
  have hAP : A * (G * X * H) = 1 := by rw [← Matrix.mul_assoc A (G * X) H, h, hH]
  have hAP' : A' * (G * X' * H) = 1 := by rw [← Matrix.mul_assoc A' (G * X') H, h', hH]
  have hPA : (G * X * H) * A = 1 := mul_eq_one_comm.1 hAP
  have hX : X = H * (G * X * H) * G := by
    calc X = (H * G) * X * (H * G) := by rw [hHG, Matrix.one_mul, Matrix.mul_one]
      _ = H * (G * X * H) * G := by simp only [Matrix.mul_assoc]
  have hX' : X' = H * (G * X' * H) * G := by
    calc X' = (H * G) * X' * (H * G) := by rw [hHG, Matrix.one_mul, Matrix.mul_one]
      _ = H * (G * X' * H) * G := by simp only [Matrix.mul_assoc]
  have key : c • (G * X * H) = c • (G * X' * H) := by
    calc c • (G * X * H) = (G * X * H) * ((c • A') * (G * X' * H)) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, hAP', Matrix.mul_one]
      _ = (G * X * H) * ((c • A) * (G * X' * H)) := by rw [e]
      _ = c • (G * X' * H) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, hPA, Matrix.one_mul]
  calc c • X = H * (c • (G * X * H)) * G := by
        conv_lhs => rw [hX]
        rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = H * (c • (G * X' * H)) * G := by rw [key]
    _ = c • X' := by
        conv_rhs => rw [hX']
        rw [Matrix.mul_smul, Matrix.smul_mul]
