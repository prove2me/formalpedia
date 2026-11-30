-- Prove2me | solution 1 for P2M_GlobalTheory_ColFilt_eq_zero_of__Term_556617533bba
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:13:25.492103+00:00
-- url     : https://prove2.me/submissions/b1abe01e-cdba-4298-a857-780b8a2f6c14

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveTotalOfColumns
import Theorems.hex_6e.hex_3f.Thm_P2M_GlobalTheory_ColFilt__Term_zero_ec43401aa586

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.ColFilt
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {K : CochainComplex C ℤ} {Col : ℤ → CochainComplex C ℤ} (ι : ∀ p k t, p + k = t → ((Col p).X k ⟶ K.X t))
  (I : CochainComplex C ℤ)
variable {ι}
variable (ι) {J : Type*} (Ij : J → CochainComplex C ℤ) (e : J → ℤ)
variable {ι}
variable [HasZeroObject C]
namespace GlobalTheory.ColFilt
theorem _root_.solution {L : CochainComplex C ℤ} {p : ℤ} {h : p + 0 = p} {Y : C} {f : L.X p ⟶ Y}
    (hf : ιTerm L p 0 p h ≫ f = 0) : f = 0 := by
  rw [ιTerm_zero] at hf
  exact (((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (L.X p)).inv_hom_id_assoc f).symm.trans
    (congrArg (fun g => (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (L.X p)).inv ≫ g) hf)).trans comp_zero
end GlobalTheory.ColFilt
