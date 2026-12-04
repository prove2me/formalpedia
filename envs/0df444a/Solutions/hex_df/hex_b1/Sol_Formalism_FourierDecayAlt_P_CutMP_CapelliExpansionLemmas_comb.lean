-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas.comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:21:19.450152+00:00
-- url     : https://prove2.me/submissions/e76402d3-abe4-4d97-821b-13a89ad4d29e

import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Definitions.hex_f9.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepABorder
import Definitions.hex_c8.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepALevel
import Theorems.hex_53.hex_12.Thm_Formalism_FourierDecayAlt_P_CutMP_CapelliExpansionLemmas_sign_antisymmetric
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.QnWCellW.cN_val


section
open Matrix Finset Filter Topology
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
section Level
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {z z' : Fin (2 * r + k + 1) → ℂ} {l : Fin r}
  {D : Set (Mx k r)}
variable (R : Rules) (hz : inWb k r z) (hz' : inWb k r z') (hD : IsDom k r z z' l.castSucc D) {J : Mx k r → E}
  (hJ : SmoothLev k r l.castSucc D J) (hl : LeftEq k r z l.castSucc D J) (hr : RightEq k r z' l.castSucc D J)
end Level
section Comb
private theorem skip1_val_eq_ite {n : ℕ} (a : Fin n) (b : Fin (n - 1)) :
    ((skip1 a b : Fin n) : ℕ) = if (b : ℕ) < a then (b : ℕ) else b + 1 := by
  unfold skip1
  split_ifs <;> rfl
private theorem skip2_val_eq_ite {n : ℕ} (a b : Fin n) (j : Fin (n - 2)) :
    ((skip2 a b j : Fin n) : ℕ) = if (j : ℕ) < a then (j : ℕ) else if (j : ℕ) + 1 < b then j + 1 else j + 2 := by
  unfold skip2
  split_ifs <;> rfl
private theorem skip1_eq_succAbove {t : ℕ} (s : Fin (t + 1)) (w : Fin t) : skip1 s w = s.succAbove w := by
  apply Fin.ext
  rw [skip1_val_eq_ite]
  by_cases h : (w : ℕ) < s
  · rw [if_pos h, Fin.succAbove_of_castSucc_lt s w (by rw [Fin.lt_def, Fin.coe_castSucc]; exact h)]
    simp
  · rw [if_neg h, Fin.succAbove_of_le_castSucc s w (by rw [Fin.le_def, Fin.coe_castSucc]; omega)]
    simp
private theorem skip1_skip1_val_eq_skip2_min_max {t : ℕ} (s : Fin (t + 1)) (w : Fin t) (j : Fin (t + 1 - 2)) :
    ((skip1 s (skip1 w j) : Fin (t + 1)) : ℕ) = (skip2 (min (skip1 s w) s) (max (skip1 s w) s) j : ℕ) := by
  have hmin : ((min (skip1 s w) s : Fin (t + 1)) : ℕ) = min ((skip1 s w : Fin (t + 1)) : ℕ) (s : ℕ) := by
    rcases _root_.le_total (skip1 s w) s with h | h
    · rw [_root_.min_eq_left h, _root_.min_eq_left (Fin.le_def.mp h)]
    · rw [_root_.min_eq_right h, _root_.min_eq_right (Fin.le_def.mp h)]
  have hmax : ((max (skip1 s w) s : Fin (t + 1)) : ℕ) = max ((skip1 s w : Fin (t + 1)) : ℕ) (s : ℕ) := by
    rcases _root_.le_total (skip1 s w) s with h | h
    · rw [_root_.max_eq_right h, _root_.max_eq_right (Fin.le_def.mp h)]
    · rw [_root_.max_eq_left h, _root_.max_eq_left (Fin.le_def.mp h)]
  have hj := j.isLt
  have hw := w.isLt
  have hs := s.isLt
  rw [skip2_val_eq_ite, hmin, hmax, skip1_val_eq_ite s (skip1 w j), skip1_val_eq_ite s w, skip1_val_eq_ite w j]
  simp only [Nat.min_def, Nat.max_def]
  split_ifs <;> omega
end Comb
section Alg
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {l : Fin r} {D : Set (Mx k r)}
  (hD : IsOpen D) (z z' : Fin (2 * r + k + 1) → ℂ) (Y : ℂ)
end Alg
section Comb2
end Comb2
section Alg2
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {l : Fin r} {D : Set (Mx k r)}
  (hD : IsOpen D) (z z' : Fin (2 * r + k + 1) → ℂ) (Y : ℂ)
end Alg2
end Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas
end
end

set_option autoImplicit false
open Matrix Finset Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas
theorem _root_.solution {M : Type*} [AddCommGroup M] [Module ℂ M] {t : ℕ} (β α' : Fin (t + 1) → ℂ)
    (Θ : Fin (t + 1) → Fin (t + 1) → (Fin (t + 1 - 2) → Fin (t + 1)) → (Fin (t + 1 - 2) → Fin (t + 1)) → M) :
    (∑ s : Fin (t + 1), ∑ T : Fin (t + 1), ∑ w : Fin t, ∑ x : Fin t,
      (((sg2 s (skip1 s w) * sg2 T (skip1 T x) : ℤ) : ℂ) * β s * α' (skip1 T x)) •
        Θ (skip1 s w) T (skip1 s ∘ skip1 w) (skip1 T ∘ skip1 x)) =
      -∑ w : Fin (t + 1), ∑ w' : Fin (t + 1), ∑ x : Fin (t + 1), ∑ x' : Fin (t + 1),
        if w ≠ w' ∧ x ≠ x' then (((sg2 w w' * sg2 x x' : ℤ) : ℂ) * (α' x' * β w')) •
          Θ w x (skip2 (min w w') (max w w')) (skip2 (min x x') (max x x')) else 0 := by
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => arg 1; arg 2; ext w'; rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  simp only [ite_and]
  rw [Fin.sum_univ_succAbove _ s]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, Finset.sum_const_zero, zero_add, Fin.succAbove_ne,
    not_false_eq_true]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_succAbove _ T]
  simp only [not_true_eq_false, ↓reduceIte, zero_add]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hTj : ¬T = T.succAbove j := (Fin.succAbove_ne T j).symm
  rw [if_pos hTj, ← skip1_eq_succAbove s i, ← skip1_eq_succAbove T j]
  have h1 : (skip1 s ∘ skip1 i : Fin (t + 1 - 2) → Fin (t + 1)) = skip2 (min (skip1 s i) s) (max (skip1 s i) s) :=
    funext fun k => Fin.ext (skip1_skip1_val_eq_skip2_min_max s i k)
  have h2 : (skip1 T ∘ skip1 j : Fin (t + 1 - 2) → Fin (t + 1)) = skip2 (min T (skip1 T j)) (max T (skip1 T j)) := by
    rw [_root_.min_comm, _root_.max_comm]
    exact funext fun k => Fin.ext (skip1_skip1_val_eq_skip2_min_max T j k)
  have hne : s ≠ skip1 s i := by
    rw [skip1_eq_succAbove s i]
    exact (Fin.succAbove_ne s i).symm
  rw [h1, h2, sign_antisymmetric hne, ← neg_smul]
  congr 1
  push_cast
  ring
end Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas
