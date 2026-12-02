-- Prove2me | solution 1 for P2M_Formalism_FourierDecayAlt_P_Qx6_borderFull__1fa530123169
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:17:29.956866+00:00
-- url     : https://prove2.me/submissions/73717767-2006-4ac5-8545-7c0481556cd4

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_4b.hex_d8.Thm_Formalism_FourierDecayAlt_P_Qx6_commute_Tm_E
import Theorems.hex_93.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx6_commute_Tm_Tm
import Theorems.hex_72.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx6_commute_Tm_qminor
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {A : Type} [Ring A] [Algebra ℂ A] {n m : ℕ} {E : Fin n → Fin n → A} {e es : Fin n} {v : Fin m → Fin n}
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution (hB : BorderFull) (hE : GlRel E) (hv : IsBorder e es v) (u : ℂ) :
    qminor E (bE e (bS v es)) (bE e (bS v es)) u =
        Tm E (u - (m : ℂ) - 1) es es * qminor E v v (u - 1) * Tm E u e e
        - (∑ w : Fin m, ∑ x : Fin m, (((-1 : ℤ) ^ ((w : ℕ) + (x : ℕ)) : ℤ) : A) *
            (E es (v x) * qminor E (v ∘ skip1 w) (v ∘ skip1 x) (u - 1) * Tm E u e e * E (v w) es))
        - (∑ w : Fin m, ∑ x : Fin m, (((-1 : ℤ) ^ ((w : ℕ) + (x : ℕ)) : ℤ) : A) *
            (Tm E (u - (m : ℂ) - 1) es es * E (v w) e * qminor E (v ∘ skip1 w) (v ∘ skip1 x) (u - 2) * E e (v x)))
        - (∑ w : Fin m, ∑ w' : Fin m, ∑ x : Fin m, ∑ x' : Fin m,
            if w ≠ w' ∧ x ≠ x' then ((sg2 w w' * sg2 x x' : ℤ) : A) *
              (E (v w) e * E es (v x) *
                qminor E (v ∘ skip2 (min w w') (max w w')) (v ∘ skip2 (min x x') (max x x')) (u - 2) *
                E e (v x') * E (v w') es)
            else 0)
        + (((-1 : ℤ) ^ (m + 1) : ℤ) : A) * (E es e * qminor E (bE e v) (bS v es) (u - 1))
        + ∑ w : Fin m, (((-1 : ℤ) ^ ((w : ℕ) + 1 + m) : ℤ) : A) *
            (E (v w) e * qminor E (Fin.snoc (α := fun _ => Fin n) (v ∘ skip1 w) es ∘ Fin.cast (by
                have := w.isLt; omega)) v (u - 1) * E e es) := by
  rw [hB A n m E e es v hE hv u]
  obtain ⟨_, hee, hve, hvs⟩ := hv
  have c1 : Tm E u e e * qminor E v v (u - 1) * Tm E (u - (m : ℂ) - 1) es es =
      Tm E (u - (m : ℂ) - 1) es es * qminor E v v (u - 1) * Tm E u e e := by
    have h1 := (commute_Tm_qminor hE u (u - 1) hve hve).eq
    have h2 := (commute_Tm_qminor hE (u - (m : ℂ) - 1) (u - 1) hvs hvs).eq
    have h3 := (commute_Tm_Tm hE u (u - (m : ℂ) - 1) hee hee.symm).eq
    rw [h1, mul_assoc, h3, ← mul_assoc, ← h2]
  have c2 : ∀ w x : Fin m, E es (v x) * Tm E u e e * qminor E (v ∘ skip1 w) (v ∘ skip1 x) (u - 1) * E (v w) es =
      E es (v x) * qminor E (v ∘ skip1 w) (v ∘ skip1 x) (u - 1) * Tm E u e e * E (v w) es := by
    intro w x
    have h1 := (commute_Tm_qminor hE u (u - 1) (a := v ∘ skip1 w) (b := v ∘ skip1 x) (fun i => hve _)
      (fun i => hve _)).eq
    rw [mul_assoc (E es (v x)), h1, ← mul_assoc]
  have c3 : ∀ w x : Fin m, E (v w) e * qminor E (v ∘ skip1 w) (v ∘ skip1 x) (u - 2) *
        Tm E (u - (m : ℂ) - 1) es es * E e (v x) =
      Tm E (u - (m : ℂ) - 1) es es * E (v w) e * qminor E (v ∘ skip1 w) (v ∘ skip1 x) (u - 2) * E e (v x) := by
    intro w x
    have h1 := (commute_Tm_qminor hE (u - (m : ℂ) - 1) (u - 2) (a := v ∘ skip1 w) (b := v ∘ skip1 x)
      (fun i => hvs _) (fun i => hvs _)).eq
    have h2 := (commute_Tm_E hE (u - (m : ℂ) - 1) (hvs w).symm hee).eq
    rw [mul_assoc (E (v w) e), ← h1, ← mul_assoc, ← h2]
  simp only [c1, c2, c3]
end Formalism.FourierDecayAlt.P.Qx6
