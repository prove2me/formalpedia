-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.ycond_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:05:34.037905+00:00
-- url     : https://prove2.me/submissions/8a665a69-8bfc-4006-85fc-215b0b70c9f9

import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_b3.hex_aa.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RecursionWithDensities
import Theorems.hex_2b.hex_e8.Thm_P2M_Formalism_MainNotions_ColumnSystems_Pf_glAct_mul__b193c896ff19
import Theorems.hex_35.hex_cc.Thm_Formalism_MainNotions_ColumnSystems_Pf_chWt_add
import Theorems.hex_7b.hex_2c.Thm_Formalism_MainNotions_ColumnSystems_Pf_ycond_of_stable
import Theorems.hex_7b.hex_44.Thm_Formalism_MainNotions_G_PolBridge_ycond_le
import Theorems.hex_7f.hex_5e.Thm_Formalism_MainNotions_G_PolBridge_ycond_stable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.PolBridge
variable {K : Type} [Field K] [CharZero K] {N r : ℕ} [NeZero r]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (LL : ChainLetters N) (j : ℕ) (M M' : WithTop ℤ) {f h : MvPolynomial (Fin N × Fin r) K}
    (hf : f ∈ YCond K (r := r) LL j M) (hh : h ∈ YCond K (r := r) LL j M') :
    f * h ∈ YCond K (r := r) LL j (M + M') := by
  classical
  have key : YCond K (r := r) LL j M * YCond K (r := r) LL j M' ≤ YCond K (r := r) LL j (M + M') := by
    refine ycond_of_stable LL j _ _ ?_ ?_
    · refine Submodule.mul_le.2 fun f hf h hh => ?_
      have h1 := ycond_le LL j M hf
      have h2 := ycond_le LL j M' hh
      rw [MvPolynomial.mem_restrictSupport_iff] at h1 h2 ⊢
      intro m hm
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul f h (Finset.mem_coe.1 hm))
      have a1 : ((chWt LL j 0 a : ℤ) : WithTop ℤ) ≤ M := h1 (Finset.mem_coe.2 ha)
      have a2 : ((chWt LL j 0 b : ℤ) : WithTop ℤ) ≤ M' := h2 (Finset.mem_coe.2 hb)
      show ((chWt LL j 0 (a + b) : ℤ) : WithTop ℤ) ≤ M + M'
      rw [chWt_add, WithTop.coe_add]
      exact add_le_add a1 a2
    · intro c d x hx
      refine Submodule.mul_induction_on hx (fun f hf h hh => ?_) (fun x y hx hy => ?_)
      · rw [glAct_mul']
        exact Submodule.add_mem _ (Submodule.mul_mem_mul (ycond_stable LL j M c d f hf) hh)
          (Submodule.mul_mem_mul hf (ycond_stable LL j M' c d h hh))
      · rw [map_add]
        exact Submodule.add_mem _ hx hy
  exact key (Submodule.mul_mem_mul hf hh)
end Formalism.MainNotions.ColumnSystems.Pf
