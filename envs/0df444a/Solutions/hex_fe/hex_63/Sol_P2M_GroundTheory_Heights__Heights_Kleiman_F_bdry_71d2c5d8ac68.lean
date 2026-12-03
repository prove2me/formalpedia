-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_F_bdry_71d2c5d8ac68
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:06:02.496485+00:00
-- url     : https://prove2.me/submissions/f8775ee8-2df1-48be-82de-99c305144e6e

import Mathlib
import Definitions.hex_4b.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistSplitLoc
import Definitions.hex_bd.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistSplitCech
import Theorems.hex_01.hex_30.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_Fmap_zero_281d095fc17f
import Theorems.hex_c6.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_Fmap_mem_a876588ab10c
import Theorems.hex_e3.hex_54.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_F_d_6810f8cf7ced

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
theorem _root_.solution (i : ℕ) (z : Cech.Cochain (fun K : Chart x => ↥(((G.twist (B.pow n)).twist (twistSys S x c)).sub K)) i)
    (hz : z ∈ Cech.bdry (fun K : Chart x => ↥(((G.twist (B.pow n)).twist (twistSys S x c)).sub K))
      ((G.twist (B.pow n)).twist (twistSys S x c)).res i) :
    Fmap η M₀ n c hG hB i z ∈ Cech.bdryDeg (locSys (MvPolynomial (Fin (r + 1)) S) N (TwM η M₀))
      (degLoc (twGraded η M₀) c) locResS i := by
  cases i with
  | zero =>
    have h0 : z = 0 := by
      change z ∈ (⊥ : Submodule S _) at hz
      exact (Submodule.mem_bot _).mp hz
    subst h0
    rw [Fmap_zero]
    exact Submodule.zero_mem _
  | succ i =>
    change z ∈ LinearMap.range _ at hz
    obtain ⟨t, rfl⟩ := LinearMap.mem_range.mp hz
    rw [F_d]
    exact Submodule.mem_map.mpr ⟨Fmap η M₀ n c hG hB i t, Fmap_mem η M₀ n c hG hB i t, rfl⟩
end GroundTheory.Heights₂.Heights.Kleiman
