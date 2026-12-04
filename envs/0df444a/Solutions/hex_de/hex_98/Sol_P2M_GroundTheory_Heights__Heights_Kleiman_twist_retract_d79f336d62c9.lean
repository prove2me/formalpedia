-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_twist_retract_d79f336d62c9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:14:05.529705+00:00
-- url     : https://prove2.me/submissions/ff0a284e-bb70-4058-9e85-657ed5e716ea

import Mathlib
import Definitions.hex_bd.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistSplitCech
import Definitions.hex_91.hex_18.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwistSplit
import Theorems.hex_fe.hex_63.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_F_bdry_71d2c5d8ac68
import Theorems.hex_e3.hex_54.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_F_d_6810f8cf7ced
import Theorems.hex_12.hex_18.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_Fmap_add_6cd54d27859e
import Theorems.hex_c6.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_Fmap_mem_a876588ab10c
import Theorems.hex_01.hex_30.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_Fmap_zero_281d095fc17f
import Theorems.hex_73.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_G_bdry_343c7e9a6a18
import Theorems.hex_bd.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_Gm_d_99c186f14370
import Theorems.hex_b1.hex_55.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_gm_Fmap_9d58a2e12f36
import Theorems.hex_0a.hex_48.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_gm_add_c5bd9f1d7b7f
import Theorems.hex_76.hex_af.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_gm_zero_778d49cf69e2
import Theorems.hex_69.hex_91.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_quot_retract_8a56b0c91473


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
open MvPolynomial
noncomputable section
universe u w
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω} {r : ℕ} (η : Fin (r + 1) → Ω) (M₀ : FinGradedSub (S := S) (x := x) Ω) (n : ℕ) (c : ℤ)
  {G B : SubSystem S x Ω} (hG : ∀ I, M₀.tilde 0 I = G.sub I)
  (hB : ∀ I, Submodule.span (chartRing S x I) (Set.range η) = B.sub I)
include hG hB
namespace GroundTheory.Heights₂.Heights.Kleiman
theorem _root_.solution (i : ℕ) :
    ∃ (ι : ((G.twist (B.pow n)).twist (twistSys S x c)).H i →+ cohom (twGraded η M₀) i c)
      (π : cohom (twGraded η M₀) i c →+ ((G.twist (B.pow n)).twist (twistSys S x c)).H i),
      ∀ z, π (ι z) = z := by
  have hker : ∀ z : Cech.Cochain (fun K : Chart x => ↥(((G.twist (B.pow n)).twist (twistSys S x c)).sub K)) i,
      Cech.d _ ((G.twist (B.pow n)).twist (twistSys S x c)).res i z = 0 →
      Cech.d _ locResS i (Fmap η M₀ n c hG hB i z) = 0 := by
    intro z hz
    rw [← F_d, hz, Fmap_zero]
  have hker' : ∀ (s : Cech.Cochain (locSys (MvPolynomial (Fin (r + 1)) S) N (TwM η M₀)) i)
      (hs : s ∈ Cech.Cdeg (locSys (MvPolynomial (Fin (r + 1)) S) N (TwM η M₀)) (degLoc (twGraded η M₀) c) i),
      Cech.d _ locResS i s = 0 →
      Cech.d _ ((G.twist (B.pow n)).twist (twistSys S x c)).res i (Gm η M₀ n c hG hB i s hs) = 0 := by
    intro s hs h0
    rw [← Gm_d η M₀ n c hG hB i s hs (by rw [h0]; exact Submodule.zero_mem _)]
    funext K
    apply Subtype.ext
    change gm η M₀ n c (i + 1) (Cech.d _ locResS i s) K = 0
    rw [h0, gm_zero]
  let f : LinearMap.ker (Cech.d (fun K : Chart x => ↥(((G.twist (B.pow n)).twist (twistSys S x c)).sub K))
        ((G.twist (B.pow n)).twist (twistSys S x c)).res i) →+
      Cech.cocyDeg (locSys (MvPolynomial (Fin (r + 1)) S) N (TwM η M₀)) (degLoc (twGraded η M₀) c) locResS i :=
    { toFun := fun z => ⟨Fmap η M₀ n c hG hB i z.1, Submodule.mem_inf.mpr
        ⟨LinearMap.mem_ker.mpr (hker z.1 (LinearMap.mem_ker.mp z.2)), Fmap_mem η M₀ n c hG hB i z.1⟩⟩
      map_zero' := Subtype.ext (Fmap_zero η M₀ n c hG hB i)
      map_add' := fun a b => Subtype.ext (Fmap_add η M₀ n c hG hB i a.1 b.1) }
  let g : Cech.cocyDeg (locSys (MvPolynomial (Fin (r + 1)) S) N (TwM η M₀)) (degLoc (twGraded η M₀) c) locResS i →+
      LinearMap.ker (Cech.d (fun K : Chart x => ↥(((G.twist (B.pow n)).twist (twistSys S x c)).sub K))
        ((G.twist (B.pow n)).twist (twistSys S x c)).res i) :=
    { toFun := fun y => ⟨Gm η M₀ n c hG hB i y.1 (Submodule.mem_inf.mp y.2).2,
        LinearMap.mem_ker.mpr (hker' _ _ (LinearMap.mem_ker.mp (Submodule.mem_inf.mp y.2).1))⟩
      map_zero' := Subtype.ext (funext fun K => Subtype.ext (gm_zero η M₀ n c i K))
      map_add' := fun a b => Subtype.ext (funext fun K => Subtype.ext (gm_add η M₀ n c i a.1 b.1 K)) }
  refine quot_retract _ _ f g ?_ ?_ ?_
  · intro z hz
    exact F_bdry η M₀ n c hG hB i z.1 hz
  · intro y hy
    exact G_bdry η M₀ n c hG hB i y.1 (Submodule.mem_inf.mp y.2).2 hy
  · intro z
    apply Subtype.ext
    funext K
    apply Subtype.ext
    exact gm_Fmap η M₀ n c hG hB i z.1 K
end GroundTheory.Heights₂.Heights.Kleiman
