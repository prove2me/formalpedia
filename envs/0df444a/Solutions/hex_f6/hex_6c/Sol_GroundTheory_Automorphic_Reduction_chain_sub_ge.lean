-- Prove2me | solution 1 for GroundTheory.Automorphic.Reduction.chain_sub_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:34:33.214812+00:00
-- url     : https://prove2.me/submissions/91104df2-92c3-4f6f-9476-72084868160d

import Mathlib
import Definitions.hex_d5.hex_74.Def_GroundTheory_AutomorphicForms_RealIwasawaSubgroups
import Definitions.hex_cf.hex_07.Def_GroundTheory_AutomorphicForms_ReductionLocalVolumeTorus
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one



set_option autoImplicit false
open MeasureTheory Set Finset Real
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Reduction
variable {m : ℕ} {x : Fin (m + 1) → ℝ} {L : ℝ}
namespace GroundTheory.Automorphic.Reduction
theorem _root_.solution (hx : ∀ l : Fin m, L ≤ x l.castSucc - x l.succ) :
    ∀ k : ℕ, ∀ i : Fin (m + 1), ∀ hk : (i : ℕ) + k < m + 1,
      (k : ℝ) * min L 0 ≤ x i - x ⟨i + k, hk⟩
  | 0 => fun i hk => by simp
  | k + 1 => fun i hk => by
      have h1 := solution hx k i (by omega)
      have hl : (i : ℕ) + k < m := by omega
      have h2 := hx ⟨i + k, hl⟩
      have e1 : (⟨i + k, hl⟩ : Fin m).castSucc = ⟨i + k, by omega⟩ := rfl
      have e2 : (⟨i + k, hl⟩ : Fin m).succ = ⟨i + (k + 1), hk⟩ := by ext; simp; omega
      rw [e1, e2] at h2
      push_cast
      nlinarith [min_le_left L 0]
end GroundTheory.Automorphic.Reduction
