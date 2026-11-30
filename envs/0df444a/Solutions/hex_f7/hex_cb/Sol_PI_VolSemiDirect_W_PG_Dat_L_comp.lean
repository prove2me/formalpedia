-- Prove2me | solution 1 for PI.VolSemiDirect.W.PG.Dat.L_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T23:57:31.617551+00:00
-- url     : https://prove2.me/submissions/4de56329-5347-432d-b3d8-2f506aa1017b

import Mathlib
import Definitions.hex_2f.hex_e7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ModVec
import Definitions.hex_c5.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ModComp
import Theorems.hex_b3.hex_9e.Thm_PI_VolSemiDirect_W_PG_Dat_h_e_L
import Theorems.hex_a7.hex_39.Thm_PI_VolSemiDirect_W_PG_Dat_pW_L
import Theorems.hex_79.hex_87.Thm_PI_VolSemiDirect_W_PG_Dat_L_apply
import Theorems.hex_ae.hex_61.Thm_PI_VolSemiDirect_W_PG_Dat_h_add_left
import Theorems.hex_cd.hex_ad.Thm_PI_VolSemiDirect_W_PG_Dat_h_add_right
import Theorems.hex_b5.hex_4b.Thm_PI_VolSemiDirect_W_PG_Dat_h_smul_right
import Theorems.hex_2c.hex_c3.Thm_PI_VolSemiDirect_W_PG_Dat_h_sum_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolSemiDirect PI.VolSemiDirect.W PI.VolSemiDirect.W.PG
open Formalism.UG
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] {r : ℕ}
open PI.VolSemiDirect.W.PG.Dat
variable {D : Dat A n r}
namespace PI.VolSemiDirect.W.PG.Dat
theorem _root_.solution (H : D.Hyp) {w w' : Fin r → n → A} (s s' : Fin r → Fin r → A)
    (hw : ∀ a, IsW D (w a)) (hw' : ∀ a, IsW D (w' a)) (v : n → A) :
    D.L w s (D.L w' s' v) =
      D.L (w + w') (fun a b => s a b + s' a b - D.h (w a) (w' b)) v := by
  have _hw := hw
  have h1 : ∀ c, D.h (D.e c) (D.L w' s' v) = D.h (D.e c) v := h_e_L H s' hw' v
  have h3 : ∀ a, D.h (w a) (D.pW (D.L w' s' v)) =
      D.h (w a) (D.pW v) + ∑ d, D.h (D.e d) v * D.h (w a) (w' d) := fun a => by
    rw [pW_L H s' hw', h_add_right, h_sum_right]
    simp only [h_smul_right]
  have hZ : ∑ b, D.h (D.e b) v • ∑ a, D.h (w a) (w' b) • D.e a =
      ∑ a, (∑ d, D.h (D.e d) v * D.h (w a) (w' d)) • D.e a := by
    simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  have hB : ∀ b, D.h (D.e b) v • ((w + w') b +
        ∑ a, (s a b + s' a b - D.h (w a) (w' b)) • D.e a) =
      D.h (D.e b) v • (w b + ∑ a, s a b • D.e a) + D.h (D.e b) v • (w' b + ∑ a, s' a b • D.e a) -
        D.h (D.e b) v • ∑ a, D.h (w a) (w' b) • D.e a := fun b => by
    simp only [Pi.add_apply, add_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      smul_add, smul_sub]
    abel
  have hA : ∀ a, D.h ((w + w') a) (D.pW v) • D.e a =
      D.h (w a) (D.pW v) • D.e a + D.h (w' a) (D.pW v) • D.e a := fun a => by
    rw [Pi.add_apply, h_add_left, add_smul]
  rw [L_apply D w s, L_apply D (w + w')]
  simp only [h1, h3, add_smul, Finset.sum_add_distrib]
  rw [L_apply D w' s']
  simp only [hB, hA, Finset.sum_add_distrib, Finset.sum_sub_distrib, hZ]
  abel
end PI.VolSemiDirect.W.PG.Dat
