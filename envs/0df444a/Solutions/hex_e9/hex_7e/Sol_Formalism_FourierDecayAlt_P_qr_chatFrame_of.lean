-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.qr_chatFrame_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:00:36.135946+00:00
-- url     : https://prove2.me/submissions/4cea85b9-4e51-40d8-84dd-e1d8e89c3e33

import Definitions.hex_41.hex_47.Def_Formalism_HermitianCurvature_FrameMinor
import Definitions.hex_ba.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorRepresentations
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_ff.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AnisotropicColumnSums
import Theorems.hex_b6.hex_4f.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_chat_gen
import Theorems.hex_a1.hex_2e.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_sum_last
import Theorems.hex_69.hex_40.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_mdim_last
import Theorems.hex_b2.hex_33.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_bcol_inWb
import Theorems.hex_ec.hex_eb.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_herm_bcol_eq_ite
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_3f.hex_d0.Thm_Formalism_FourierDecayAlt_P_relation_representation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open AnisotropicColumnSums
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.Qr.FrameMinor → Formalism.FourierDecayAlt.Qr.ChatFrame := by
  intro hFM E _ _ k r D hD x Bs hx hxx hB u φ g hg
  set P : Matrix (Fin (mdim k r (Fin.last r))) (Fin (mdim k r (Fin.last r))) ℂ :=
    Matrix.of fun c j => bcol k r x Bs j (posL k r (Fin.last r) c) with hP
  set Q : Matrix (Fin (mdim k r (Fin.last r))) (Fin (mdim k r (Fin.last r))) ℂ :=
    Matrix.of fun j d => herm (Hpk k r) (bvec (posL k r (Fin.last r) d)) (bcol k r x Bs j) * nrm k r x j with hQ
  have hQP : Q * P = 1 := by
    ext j j'
    rw [Matrix.mul_apply, Matrix.one_apply, ← gram hxx hB j j', ← sum_last (bcol_inWb hx hB j'), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    simp only [hP, hQ, Matrix.of_apply]
    ring
  have hPQ : P * Q = 1 := mul_eq_one_comm.1 hQP
  let la : Fin (mdim k r (Fin.last r)) := ⟨k, by rw [mdim_last]; omega⟩
  let ι : Fin k → Fin (mdim k r (Fin.last r)) := fun a => ⟨a.val, by rw [mdim_last]; omega⟩
  have hβP : ∀ j, ((fun j => herm (Hpk k r) (bvec (posL k r (Fin.last r) j)) x) ᵥ* P) j =
      if j.val < k then 0 else herm (Hpk k r) x x := by
    intro j
    rw [← herm_bcol_eq_ite hB j, ← sum_last (bcol_inWb hx hB j)]
    rfl
  have hcol : (fun j => x (posL k r (Fin.last r) j)) = fun p => P p la := by
    funext p
    simp [hP, bcol, la]
  have key := chat_gen (mdim k r (Fin.last r)) k mdim_last (Module.End ℂ (SV k r (Fin.last r) D E))
    (EV k r (Fin.last r) D E) P Q la rfl ι (fun _ => rfl) (relation_representation E k r 0 (Fin.last r) D hD).1 hQP hPQ u
    (fun j => herm (Hpk k r) (bvec (posL k r (Fin.last r) j)) x) (by
      intro j hj
      rw [hβP, if_pos]
      have h1 : j.val < k + 1 := lt_of_lt_of_eq j.isLt mdim_last
      have : j.val ≠ k := fun e => hj (Fin.ext e)
      omega)
  rw [hcol, key, hβP, if_neg (by simp [la])]
  have hm := hFM E k r k D hD Bs hB.1 P Q ι (fun a b e => Fin.ext (by have e' := congrArg Fin.val e; exact e'))
    (by
      intro a c
      simp [hP, bcol, ι])
    (by
      intro b d
      simp [hQ, bcol, nrm, ι])
    u φ g hg
  rw [← hm]
  rfl
end Formalism.FourierDecayAlt.P
