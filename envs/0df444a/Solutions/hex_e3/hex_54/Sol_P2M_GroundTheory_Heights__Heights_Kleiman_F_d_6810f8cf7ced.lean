-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_F_d_6810f8cf7ced
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:54:09.93672+00:00
-- url     : https://prove2.me/submissions/9c6f209f-fdc0-4509-a7ce-69e87da797c5

import Mathlib
import Definitions.hex_4b.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistSplitLoc
import Definitions.hex_bd.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistSplitCech
import Theorems.hex_4a.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_UT_toL_sum_b63e9ef24f82
import Theorems.hex_78.hex_af.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_UT_toL_zsmul_f0ddf9d4be5d
import Theorems.hex_b0.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_locEmb_locResS_d18b3ac72d00
import Theorems.hex_39.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_single_sum_zsmul_692c0fcaefbc
import Theorems.hex_a5.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_Kleiman__fun_emb__8bf2c647de5b
import Theorems.hex_98.hex_66.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_Fmap_pos_5851278e9d9c
import Theorems.hex_2b.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_tval_d_8d1b2f0eabc8
import Theorems.hex_2c.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_locEmb_injective_984fd01350e8
import Theorems.hex_69.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_twLocMod_subsingleton_be78395e6bcf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Pointwise AddMonoidAlgebra
noncomputable section
universe u w
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω} {r : ℕ}
variable (η : Fin (r + 1) → Ω) (M₀ : FinGradedSub (S := S) (x := x) Ω) (n : ℕ) (c : ℤ)
variable {G B : SubSystem S x Ω} (hG : ∀ I, M₀.tilde 0 I = G.sub I)
  (hB : ∀ I, Submodule.span (chartRing S x I) (Set.range η) = B.sub I)
namespace GroundTheory.Heights₂.Heights.Kleiman
theorem _root_.solution (i : ℕ) (t : Cech.Cochain (fun K : Chart x => ↥(((G.twist (B.pow n)).twist (twistSys S x c)).sub K)) i) :
    Fmap η M₀ n c hG hB (i + 1) (Cech.d _ ((G.twist (B.pow n)).twist (twistSys S x c)).res i t) =
      Cech.d (locSys (MvPolynomial (Fin (r + 1)) S) N (TwM η M₀)) locResS i (Fmap η M₀ n c hG hB i t) := by
  funext J
  by_cases hJ : J.1.1 ⊆ support x
  · apply locEmb_injective η M₀ hJ
    have e1 : UT.toL (locEmb η M₀ J.1.1 hJ (Fmap η M₀ n c hG hB (i + 1)
        (Cech.d _ ((G.twist (B.pow n)).twist (twistSys S x c)).res i t) J)) =
        ∑ j : J.1.1, Cech.sgn J.1.1 j • single ((n : ℤ), c) ((t (Cech.face (downI J hJ) j)) : Ω) := by
      rw [Fmap_pos η M₀ n c hG hB (i + 1) _ J hJ, ιfun_emb', tval_d, single_sum_zsmul]
      rfl
    have e2 : UT.toL (locEmb η M₀ J.1.1 hJ
        (Cech.d (locSys (MvPolynomial (Fin (r + 1)) S) N (TwM η M₀)) locResS i (Fmap η M₀ n c hG hB i t) J)) =
        ∑ j : J.1.1, Cech.sgn J.1.1 j • single ((n : ℤ), c) ((t (Cech.face (downI J hJ) j)) : Ω) := by
      rw [Cech.d_apply, map_sum, UT.toL_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hf : (Cech.face J j).1.1 ⊆ support x := (Cech.face_subset J j).trans hJ
      rw [map_zsmul, UT.toL_zsmul, locEmb_locResS η M₀ (Cech.face J j).1 J.1 hf hJ,
        Fmap_pos η M₀ n c hG hB i _ _ hf, ιfun_emb']
      rfl
    exact e1.trans e2.symm
  · have := twLocMod_subsingleton η M₀ hJ
    exact Subsingleton.elim _ _
end GroundTheory.Heights₂.Heights.Kleiman
