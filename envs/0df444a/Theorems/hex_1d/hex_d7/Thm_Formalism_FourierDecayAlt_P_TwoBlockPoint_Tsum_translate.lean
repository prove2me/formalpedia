-- Prove2me | Theorems.hex_1d.hex_d7.Thm_Formalism_FourierDecayAlt_P_TwoBlockPoint_Tsum_translate
-- name    : Formalism.FourierDecayAlt.P.TwoBlockPoint.Tsum_translate
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T21:40:29.794015+00:00
-- url     : https://prove2.me/theorems/1dd759f6-f401-4f07-85c6-8320d882cce7
-- title:
--   Two Block Point: Tsum translate
-- statement:
--   The Two Block Point construction uses the Tsum translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/TwoBlockPoint.lean#L1091-L1108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/TwoBlockPoint.lean#L1091-L1108

import Definitions.hex_ae.hex_a9.Def_Formalism_HermitianCurvature_ThetaExistenceInductiveFromPieces
import Definitions.hex_38.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstKernelExplicitFormula
import Definitions.hex_6b.hex_71.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModulusLocallyConstant
import Definitions.hex_eb.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoBlockPoint
import Theorems.hex_d2.hex_92.Thm_Formalism_FourierDecayAlt_P_A5x8_sec_fib
import Theorems.hex_6f.hex_93.Thm_Formalism_FourierDecayAlt_P_A5x8_sec_gl_coe
import Theorems.hex_ba.hex_cd.Thm_Formalism_FourierDecayAlt_P_A5x8_sec_left_eq
import Theorems.hex_96.hex_ac.Thm_Formalism_FourierDecayAlt_P_A5x8_sec_m_ext
import Theorems.hex_ba.hex_c6.Thm_Formalism_FourierDecayAlt_P_A5x8_sec_mem_int
import Theorems.hex_9c.hex_14.Thm_Formalism_FourierDecayAlt_P_A5x8_sec_right_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.DoubleCosetMeasures Formalism.FourierDecayAlt.A5 Formalism.FourierDecayAlt.A6
open scoped ComplexConjugate
open Formalism.FourierDecayAlt.P.A5x8 (sec_m sec_m_ext sec_gl sec_gl_coe sec_fib sec_right_eq sec_left_eq sec_mem_int toCos)
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TwoBlockPoint
variable {K : Type} [CommRing K] (R : Subring K)
variable {a s : ℕ}
variable {N : ℕ}

theorem Formalism.FourierDecayAlt.P.TwoBlockPoint.Tsum_translate (ψ : AddChar K ℂ) (hψ : ∀ r ∈ R, ψ r = 1) {n' : ℕ}
    (Z' : Matrix (Fin n') (Fin n') K) (Z1 : Matrix (Fin a) (Fin a) K)
    (X X1 : Matrix (Fin s) (Fin a) K) (Y Y1 : Matrix (Fin a) (Fin s) K)
    (G : Matrix (Fin s) (Fin s) K) (hX : ∀ i j, (X1 - X) i j ∈ R) (hY : ∀ i j, (Y1 - Y) i j ∈ R) :
    Tsum R ψ Z' Z1 X1 Y1 G = Tsum R ψ Z' Z1 X Y G := by sorry
