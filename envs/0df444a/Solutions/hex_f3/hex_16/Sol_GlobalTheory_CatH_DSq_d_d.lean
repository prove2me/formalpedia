-- Prove2me | solution 1 for GlobalTheory.CatH.DSq.d_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:47:06.613363+00:00
-- url     : https://prove2.me/submissions/4621a21b-dbf9-40e4-8873-52f531e0f3de

import Mathlib
import Definitions.hex_b3.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OfNatTrans
import Definitions.hex_1c.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FaceFaceApply
import Theorems.hex_b2.hex_35.Thm_GlobalTheory_CatH_DSq_sign_swap
import Theorems.hex_8b.hex_8a.Thm_GlobalTheory_CatH_DSq_term_congr
import Theorems.hex_e3.hex_5b.Thm_GlobalTheory_CatH_DSq_face_face_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory
universe v u
open GlobalTheory GlobalTheory.CatH GlobalTheory.CatH.DSq
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{0} R)
namespace GlobalTheory.CatH.DSq
theorem _root_.solution {n : ℕ} (f : Cn F n) : d F (n + 1) (d F n f) = 0 := by
  funext s
  change ∑ j : Fin (n + 3), (-1 : ℤ) ^ (j : ℕ) • (F.map (toLast j s)).hom
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (F.map (toLast i (face j s))).hom (f (face i (face j s)))) = 0
  simp only [map_sum, map_zsmul, Finset.smul_sum, smul_smul, face_face_apply]
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_involution (fun p _ => (p.1.succAbove p.2, p.2.predAbove p.1)) ?_ ?_ ?_ ?_
  · rintro ⟨j, i⟩ _
    dsimp only
    have e : ((j.succAbove i).succAbove ∘ (i.predAbove j).succAbove) = j.succAbove ∘ i.succAbove :=
      funext fun t => Fin.succAbove_succAbove_succAbove_predAbove j i t
    rw [term_congr F s f _ ((Fin.strictMono_succAbove j).monotone.comp (Fin.strictMono_succAbove i).monotone) e,
      sign_swap, neg_smul, add_neg_cancel]
  · rintro ⟨j, i⟩ _ _ h
    exact Fin.succAbove_ne j i (congrArg Prod.fst h)
  · intro _ _; exact Finset.mem_univ _
  · rintro ⟨j, i⟩ _
    simp only [Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove]
end GlobalTheory.CatH.DSq
