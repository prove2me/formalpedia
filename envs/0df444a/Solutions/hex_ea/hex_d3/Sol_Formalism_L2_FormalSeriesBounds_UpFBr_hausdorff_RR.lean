-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.UpFBr.hausdorff_RR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:27:05.332815+00:00
-- url     : https://prove2.me/submissions/ec43df80-05d1-47cb-9ef4-b589332f85f3

import Definitions.hex_ef.hex_c2.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrR
import Definitions.hex_30.hex_38.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrRP
import Theorems.hex_65.hex_2f.Thm_Formalism_L2_FormalSeriesBounds_UpFBr_mem_pow_iff
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.UpFBr
open ValuationFitting
variable {C : Type} [Field C] (V : VF C)
variable {V}
variable (V)
variable {V}
variable (V)
variable {V}
namespace Formalism.L2.FormalSeriesBounds.UpFBr
theorem _root_.solution : IsHausdorff (Ideal.span {((V.l : ℕ) : V.RR)}) V.RR where
  haus' := by
    intro x hx
    apply Subtype.ext
    show (x : C) = 0
    by_contra h0
    obtain ⟨t, ht⟩ := exists_real (V := V) h0
    obtain ⟨n, hn⟩ := exists_nat_gt t
    have h1 := hx n
    rw [SModEq.sub_mem, sub_zero, mem_pow_iff] at h1
    unfold VF.Ge at h1
    rw [ht] at h1
    exact absurd (WithTop.coe_le_coe.mp h1) (not_le.mpr hn)
end Formalism.L2.FormalSeriesBounds.UpFBr
