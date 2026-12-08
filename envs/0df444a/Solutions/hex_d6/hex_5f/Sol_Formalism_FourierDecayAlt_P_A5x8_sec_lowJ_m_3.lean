-- Prove2me | solution 3 for Formalism.FourierDecayAlt.P.A5x8.sec_lowJ_m
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:47:38.030082+00:00
-- url     : https://prove2.me/submissions/0d373a41-421a-4d8f-a894-ede9c8efa627

import Definitions.hex_ab.hex_83.Def_Formalism_HermitianCurvature_BlockKernelPropertiesOfSteps
import Definitions.hex_5f.hex_47.Def_Formalism_DoubleCosetMeasures_LatticeCoset
import Definitions.hex_79.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CharacterOrthogonalityDual
import Definitions.hex_b4.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KernelQuotientFinite
import Definitions.hex_27.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstKernelPropertiesOfHypotheses
import Definitions.hex_8b.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AddedBlockKernelSupport
import Definitions.hex_38.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstKernelExplicitFormula
import Theorems.hex_a8.hex_c9.Thm_Formalism_FourierDecayAlt_P_A5x6_addBlock_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.DoubleCosetMeasures Formalism.FourierDecayAlt.A5
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.A5x8
variable {K : Type} [CommRing K]
variable {m N : ℕ}
theorem solution (h : Point K) (c : Kˣ) (v : lowW K h.1 h.2) (ξ : Fin h.1.sum → K) :
    sec_m (sec_lowJ h c v ξ) = blkM (addBlock_sum h c) (sec_m v) 0 (ξ ᵥ* sec_m v) 1 := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold sec_m; try unfold sec_lowJ; try unfold blkM; first | rfl | omega | ring | norm_num | simp_all | grind)
