-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx5.eh_gl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T08:17:57.145507+00:00
-- url     : https://prove2.me/submissions/c4adb13e-f06d-4254-b15c-d346afc828d3

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Theorems.hex_13.hex_8b.Thm_Formalism_FourierDecayAlt_P_Qx5_RZ_comm
import Theorems.hex_8f.hex_85.Thm_Formalism_FourierDecayAlt_P_Qx5_RZ_sub
import Theorems.hex_3c.hex_32.Thm_Formalism_FourierDecayAlt_P_Qx5_RZ_zero
import Theorems.hex_9c.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx5_lieC_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_07.hex_39.Thm_Formalism_FourierDecayAlt_P_Qx2_hpart_lev
import Theorems.hex_f4.hex_a8.Thm_Formalism_FourierDecayAlt_P_Qx2_posL_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Qx2
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)} {D : Set (Mx k r)}
namespace Formalism.FourierDecayAlt.P.Qx5
theorem _root_.solution {f : Mx k r → E} (hf : SmoothLev k r i D f) {g : Mx k r} (hg : g ∈ Glev k r i ∩ D)
    (a b c d : Fin (mdim k r i)) :
    EH k r (posL k r i a) (posL k r i b) (EH k r (posL k r i c) (posL k r i d) f) g -
        EH k r (posL k r i c) (posL k r i d) (EH k r (posL k r i a) (posL k r i b) f) g =
      (if b = c then EH k r (posL k r i a) (posL k r i d) f g else 0) -
        (if d = a then EH k r (posL k r i c) (posL k r i b) f g else 0) := by
  have hL : ∀ p q : Fin (mdim k r i), LieC k r i (Matrix.single (posL k r i p) (posL k r i q) 1) := fun p q => hpart_lev i p q
  have h := RZ_comm hf hg (hL a b) (hL c d)
  have hm : Matrix.single (posL k r i a) (posL k r i b) (1 : ℂ) * Matrix.single (posL k r i c) (posL k r i d) 1 -
      Matrix.single (posL k r i c) (posL k r i d) 1 * Matrix.single (posL k r i a) (posL k r i b) 1 =
      (if b = c then Matrix.single (posL k r i a) (posL k r i d) 1 else 0) -
        (if d = a then Matrix.single (posL k r i c) (posL k r i b) 1 else 0) := by
    by_cases h1 : b = c <;> by_cases h2 : d = a
    · subst h1; subst h2; simp
    · subst h1; simp [h2, (posL_inj i).ne h2]
    · subst h2; simp [h1, (posL_inj i).ne h1]
    · simp [h1, h2, (posL_inj i).ne h1, (posL_inj i).ne h2]
  rw [hm] at h
  have h3 : RZ (Hpk k r) ((if b = c then Matrix.single (posL k r i a) (posL k r i d) 1 else 0) -
        (if d = a then Matrix.single (posL k r i c) (posL k r i b) 1 else 0)) f g =
      (if b = c then EH k r (posL k r i a) (posL k r i d) f g else 0) -
        (if d = a then EH k r (posL k r i c) (posL k r i b) f g else 0) := by
    rw [RZ_sub hf hg (by split_ifs; exacts [hL _ _, lieC_zero]) (by split_ifs; exacts [hL _ _, lieC_zero])]
    split_ifs <;> first | rfl | (simp only [RZ_zero]; done) | (simp only [RZ_zero]; rfl)
  rw [← h3, ← h]
  rfl
end Formalism.FourierDecayAlt.P.Qx5
