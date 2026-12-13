-- Prove2me | solution 2 for PositivityTheory.ThKR.map_cT_inclR
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:32:27.547104+00:00
-- url     : https://prove2.me/submissions/14c91f45-0525-4b9b-a86b-62d58d392514

import Mathlib
import Definitions.hex_4b.hex_37.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelMod
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_35.hex_e0.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelGood
import Theorems.hex_5e.hex_be.Thm_GlobalTheory_Orb_archMat_apply
import Theorems.hex_43.hex_4e.Thm_GlobalTheory_Orb_archMat_eq_archEquiv
import Theorems.hex_35.hex_05.Thm_GlobalTheory_Orb_continuous_infEmb
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Topology Set Matrix
open Formalism.UG (cT cT_mul cT_one)
open PositivityTheory PositivityTheory.ThKR
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet
open GlobalTheory.Orb (archMat archMat_apply archMat_eq_archEquiv continuous_infEmb)
open scoped TensorProduct
theorem solution {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
    (σ : E →ₐ[F] E) {a b : Type} (P : Matrix a b E) :
    (Formalism.UG.cT (σ : E →+* E) P).map (inclR R) = Formalism.UG.cT (sigR R σ) (P.map (inclR R)) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold map; try unfold inclR; try unfold Formalism.UG.cT; first | rfl | ring | abel | norm_num | simp_all | grind)
