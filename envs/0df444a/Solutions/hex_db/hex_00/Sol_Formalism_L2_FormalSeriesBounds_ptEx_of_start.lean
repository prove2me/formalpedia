-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.ptEx_of_start
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:36:48.18357+00:00
-- url     : https://prove2.me/submissions/685209da-ace5-4dbc-8da4-0f9acfc04393

import Definitions.hex_2b.hex_fd.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePTyp
import Definitions.hex_7f.hex_d9.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAllOps
import Definitions.hex_ad.hex_03.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieGermI
import Definitions.hex_12.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePIndAr
import Definitions.hex_68.hex_10.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLimTy
import Definitions.hex_66.hex_fa.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTEx
import Theorems.hex_6e.hex_34.Thm_Formalism_L2_FormalSeriesBounds_RawChart_typ_link
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_15.hex_95.Thm_Formalism_L2_FormalSeriesBounds_FBChart_chart_exp_constantCoeff
import Theorems.hex_ab.hex_fb.Thm_Formalism_L2_FormalSeriesBounds_FBChart_chart_log_constantCoeff
import Theorems.hex_ba.hex_78.Thm_Formalism_L2_FormalSeriesBounds_FBChart_raw_exlg
import Theorems.hex_1f.hex_35.Thm_Formalism_L2_FormalSeriesBounds_FBChart_raw_lgex
import Theorems.hex_2b.hex_55.Thm_Formalism_L2_FormalSeriesBounds_RawChart_allSet_add
import Theorems.hex_3a.hex_98.Thm_Formalism_L2_FormalSeriesBounds_RawChart_allSet_lim
import Theorems.hex_4d.hex_a8.Thm_Formalism_L2_FormalSeriesBounds_RawChart_allSet_teich
import Theorems.hex_dd.hex_64.Thm_Formalism_L2_FormalSeriesBounds_TypAr_typ_gen
import Theorems.hex_ff.hex_d8.Thm_Formalism_L2_FormalSeriesBounds_VLim_mul_right
import Theorems.hex_9c.hex_35.Thm_Formalism_L2_FormalSeriesBounds_Van_mul_right
import Theorems.hex_a8.hex_4d.Thm_Formalism_L2_FormalSeriesBounds_addCvFB_of
import Theorems.hex_90.hex_2b.Thm_Formalism_L2_FormalSeriesBounds_germIAll_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
variable {C : Type} [Field C]
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution (hS : AllStartFBSt) : PTExFBSt := by
  intro C _ _ V O _ _ dd Y d _ I _ p g a w hw _
  obtain ⟨L0, hL0, hL01⟩ := hS C V O dd Y d I p g w hw
  set X := Y.raw p with hX
  let M : Set (ℕ → I g ⊕ JJ I g → C) := {m | ∀ L ∈ X.AllSet V g, m * L ∈ X.AllSet V g}
  have hAdd := addCvFB_of germIAll_holds C V O dd Y d I p
  have h1 : (1 : ℕ → I g ⊕ JJ I g → C) ∈ M := fun L hL => by rwa [one_mul]
  have hadd : ∀ m m', m ∈ M → m' ∈ M → m + m' ∈ M := fun m m' hm hm' L hL => by
    rw [add_mul]; exact X.allSet_add V g hAdd p.u_int (hm L hL) (hm' L hL)
  have hmul : ∀ m m', m ∈ M → m' ∈ M → m * m' ∈ M := fun m m' hm hm' L hL => by
    rw [mul_assoc]; exact hm _ (hm' L hL)
  have hteich : ∀ c : C, V.Ge 0 c → (fun n (_ : I g ⊕ JJ I g) => c ^ n) ∈ M := fun c hc L hL =>
    X.allSet_teich V g c hc hL
  have hlim : ∀ (m : ℕ → ℕ → I g ⊕ JJ I g → C) (m' : ℕ → I g ⊕ JJ I g → C), (∀ k, m k ∈ M) → VLim V m m' → m' ∈ M :=
    fun m m' hm hmm' L hL => X.allSet_lim (Y.chart_log_constantCoeff p) (Y.chart_exp_constantCoeff p) (Y.raw_lgex p) (Y.raw_exlg p)
      (fun k => hm k L hL) (hmm'.mul_right L)
  have hroot : ∀ q : ℕ, q.Prime → q ≠ V.l → ∃ ζ : C, IsPrimitiveRoot ζ q := by
    intro q hq _
    have := Y.algClosed
    have : NeZero (q : C) := ⟨Nat.cast_ne_zero.mpr hq.ne_zero⟩
    exact HasEnoughRootsOfUnity.exists_primitiveRoot C q
  have hind := TypAr.typ_gen M hroot h1 hadd hmul hteich hlim
  have hL := hind L0 hL0
  refine ⟨_, X.typ_link V g hL ?_, ?_⟩
  · intro n k hn
    simp only [Pi.mul_apply]
    rw [if_neg hn, zero_mul]
  · intro c
    simp only [Pi.mul_apply, pow_zero]
    rw [if_pos ⟨0, pow_zero _⟩, one_mul, hL01 c]
end Formalism.L2.FormalSeriesBounds
