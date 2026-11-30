-- Prove2me | solution 1 for Formalism.FourierDecayAlt.TL.vecP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T05:16:56.552389+00:00
-- url     : https://prove2.me/submissions/8753710a-1e7a-45f1-91fb-781011c2c117

import Definitions.hex_52.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FnComm
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_d4.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CommuteAvrBvrOfCommuteSiteOps
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TL
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {r : ℕ}
namespace Formalism.FourierDecayAlt.TL
theorem _root_.solution (L : LevelData A r) (φ : A →+* A) (t : ℂ) (hal : ∀ z, φ (algebraMap ℂ A z) = algebraMap ℂ A z)
    (hp : ∀ l, φ (L.p l) = L.p l + algebraMap ℂ A t) (hf : ∀ x ∈ L.fns, φ x = x) (Y : ℂ) :
    φ (L.Ar Y) = L.Ar (Y + t) ∧ φ (L.Br Y) = L.Br (Y + t) := by
  have hT : ∀ l, φ.mapMatrix (L.Tl Y l) = L.Tl (Y + t) l := by
    intro l
    have hc : φ (L.c l) = L.c l := hf _ (by simp [R.LevelData.fns])
    have hci : φ (L.ci l) = L.ci l := hf _ (by simp [R.LevelData.fns])
    ext i j
    fin_cases i <;> fin_cases j <;> simp [R.LevelData.Tl, hal, hp, hc, hci, map_add] <;> abel
  have hTP : φ.mapMatrix (L.Tprod Y) = L.Tprod (Y + t) := by
    unfold R.LevelData.Tprod
    rw [map_list_prod, List.map_reverse, List.map_ofFn]
    have hfun : (φ.mapMatrix ∘ L.Tl Y) = L.Tl (Y + t) := funext hT
    rw [hfun]
  refine ⟨?_, ?_⟩
  · unfold R.LevelData.Ar
    rw [← hTP]
    rfl
  · unfold R.LevelData.Br
    rw [← hTP]
    rfl
end Formalism.FourierDecayAlt.TL
