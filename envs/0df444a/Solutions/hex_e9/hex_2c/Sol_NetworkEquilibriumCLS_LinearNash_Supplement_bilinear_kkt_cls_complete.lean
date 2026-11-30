-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.Supplement.bilinear_kkt_cls_complete
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:59:12.391244+00:00
-- url     : https://prove2.me/submissions/ff620dec-8d50-4f25-b127-8fbd58ae61c6
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_ec.hex_76.Thm_NetworkEquilibriumCLS_LinearNash_quadratic_cls_background
import Theorems.hex_8e.hex_0a.Thm_NetworkEquilibriumCLS_LinearNash_bilinear_checkable
import Theorems.hex_02.hex_aa.Thm_UnaryQuadraticKKT_Hardness_quadratic_kkt_cls_hard
import Theorems.hex_a2.hex_b4.Thm_NetworkEquilibriumCLS_LinearNash_quadratic_to_bilinear
import Theorems.hex_62.hex_d4.Thm_NetworkEquilibriumCLS_LinearNash_clsHard_trans
import Theorems.hex_72.hex_1f.Thm_ConstrSOSP_searchReduces_trans
import Theorems.hex_cf.hex_ae.Thm_CookPvsNP_polyTimeComputable_pairSnd
import Theorems.hex_02.hex_8c.Thm_CookPvsNP_polyTimeComputable_comp
import Theorems.hex_e4.hex_0f.Thm_CookPvsNP_stack_transfer
import Theorems.hex_10.hex_71.Thm_CookPvsNP_stack_program_polytime
import Theorems.hex_87.hex_40.Thm_CookPvsNP_polynomial_absorb

open NetworkEquilibriumCLS.LinearNash

namespace NetworkEquilibriumCLS.LinearNash.BKAux
open CookPvsNP

theorem reverse_poly (A : Type) [Fintype A] [DecidableEq A] :
    PolyTimeComputable (List.reverse : List A → List A) := by
  obtain ⟨k,hk⟩ := polynomial_absorb 3 1 1
  apply stack_program_polytime (transferProg false (fun b : Bool => b)) false true _ k
  intro w
  let s : Bool → List A := fun b => if b = false then w else []
  refine ⟨_,_, ?_, stack_transfer false (fun b : Bool => b) s, ?_⟩
  · simpa [s] using (show 3*w.length+1 ≤ w.length^k+k by specialize hk w.length; simp at hk; omega)
  · simp [transferStore,s]

theorem id_poly : PolyTimeComputable (fun x : List Bool => x) := by
  have h := polyTimeComputable_comp _ _ (reverse_poly Bool) (reverse_poly Bool)
  have he : (List.reverse ∘ List.reverse : List Bool → List Bool) = fun x => x := by
    funext x; simp
  rwa [he] at h

end NetworkEquilibriumCLS.LinearNash.BKAux

open NetworkEquilibriumCLS.LinearNash.BKAux in
theorem solution : ∃ k : ℕ, CLSComplete (bounded bilinearSearch k) := by
  obtain ⟨k0, hQ, -⟩ := quadratic_cls_background
  obtain ⟨snd, hsnd, hsndspec⟩ := CookPvsNP.polyTimeComputable_pairSnd Bool Bool
  have hval : ∀ x, bilinearSearch.valid x → quadraticSearch.valid x := by
    rintro x ⟨m, hm, p, -, hp⟩
    exact ⟨m, hm, p, hp⟩
  have hred : SearchReduces (bounded bilinearSearch k0) (bounded quadraticSearch k0) := by
    refine ⟨fun x => x, snd, id_poly, hsnd, fun x hx => ⟨hval x hx, fun t ht => ?_⟩⟩
    rw [hsndspec]
    exact ht
  have hhard : CLSHard bilinearSearch :=
    clsHard_trans UnaryQuadraticKKT.Hardness.quadratic_kkt_cls_hard quadratic_to_bilinear
  refine ⟨k0, ⟨⟨?_, ⟨k0, fun x y _ hy => hy.2⟩, bilinear_checkable k0⟩,
    ConstrSOSP.searchReduces_trans _ _ _ hred hQ.2⟩, ?_⟩
  · intro x hx
    exact hQ.1.1 x (hval x hx)
  · intro R hR
    obtain ⟨g1, g2, hg1, hg2, hg⟩ := hhard R hR
    exact ⟨g1, g2, hg1, hg2, fun s hs => ⟨(hg s hs).1, fun t ht => (hg s hs).2 t ht.1⟩⟩
