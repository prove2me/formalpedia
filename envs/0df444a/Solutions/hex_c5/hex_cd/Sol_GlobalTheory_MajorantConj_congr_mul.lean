-- Prove2me | solution 1 for GlobalTheory.MajorantConj.congr_mul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:39:20.102706+00:00
-- url     : https://prove2.me/submissions/bbc31f74-ce89-4adb-a712-7251e1876c11

import Mathlib
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
import Definitions.hex_af.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinMaximalParabolic_ba70374362366937
import Definitions.hex_6c.hex_e8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinContinuationOfDoublingMethod_c7975a4d50dc59a4
import Definitions.hex_8d.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixSDblDecZero
import Definitions.hex_72.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ArchimedeanMajorantStabilisersConjugate
import Theorems.hex_c1.hex_a3.Thm_GlobalTheory_MajorantConj_cT_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MajorantConj
open scoped Matrix
variable {A : Type} [CommRing A] (s : A →+* A) {n : ℕ}
theorem solution {J D D' : Matrix (Fin n) (Fin n) A} (b c : GL (Fin n) A) (h : Formalism.UG.cT s b.1 * J * b.1 = D)
    (h' : Formalism.UG.cT s c.1 * D * c.1 = D') : Formalism.UG.cT s (b * c).1 * J * (b * c).1 = D' := by
  rw [← h', ← h, Units.val_mul, GlobalTheory.MajorantConj.cT_mul]
  simp only [Matrix.mul_assoc]
