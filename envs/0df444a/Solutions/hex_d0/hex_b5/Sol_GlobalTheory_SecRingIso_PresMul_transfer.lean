-- Prove2me | solution 1 for GlobalTheory.SecRingIso.PresMul.transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:48:16.34771+00:00
-- url     : https://prove2.me/submissions/ece11c16-acc6-4ad1-b7ab-3bba85d490e0

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Definitions.hex_aa.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquiv
import Theorems.hex_86.hex_7b.Thm_GlobalTheory_SecRingIso_mem_iff
import Theorems.hex_3b.hex_09.Thm_GlobalTheory_SecRingIso_sv_mul
import Theorems.hex_b0.hex_fd.Thm_GlobalTheory_SecRingIso_mem_pow
import Theorems.hex_26.hex_a9.Thm_GlobalTheory_SecRingIso_exists_lin
import Theorems.hex_d6.hex_91.Thm_GlobalTheory_SecRingIso_PresMul_exists_pow
import Theorems.hex_50.hex_f5.Thm_GlobalTheory_LBGerm_gs_sub
import Theorems.hex_72.hex_9c.Thm_GlobalTheory_mem_wchart_oneTerm
import Theorems.hex_8d.hex_1d.Thm_GlobalTheory_sec_extend_of_nonzeroLocus
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.SecRingIso
open ReciprocityTheory.ChartRestriction.G.Geo.Tor LBGerm TopologicalSpace
variable {X X' Y Z : Scheme.{0}} {L : LB X} {L' : LB X'} {n m k : ℕ}
variable {θ : ∀ n : ℕ, 1 ≤ n → (H0 L' n ≃ H0 L n)}
namespace GlobalTheory.SecRingIso
namespace PresMul
theorem _root_.solution [CompactSpace X] [QuasiSeparatedSpace X] (hL : L.IsLB) (h : PresMul θ) (hn : 1 ≤ n)
    (hk : 1 ≤ k) (s : H0 L' n) (a b : H0 L' k) (e : ∀ (x : X) j, x ∈ nonzeroLocus (θ n hn s) → x ∈ ch L j →
      sv (𝟙 X) x (θ k hk a) j = sv (𝟙 X) x (θ k hk b) j) (x : X') (j : Fin 1 → L'.ι) (hx : x ∈ nonzeroLocus s)
    (hj : x ∈ ch L' j) : sv (𝟙 X') x a j = sv (𝟙 X') x b j := by
  obtain ⟨d, hd₀⟩ := exists_lin (-1) (θ k hk a) (θ k hk b)
  have hd : ∀ j, fn d j = fn (θ k hk a) j - fn (θ k hk b) j := fun j => by
    rw [hd₀, map_neg, map_one]; ring
  obtain ⟨m, hm⟩ := (sec_extend_of_nonzeroLocus X L hL n (θ n hn s)).2 k d fun y i hy hi => by
    have hi' : y ∈ ch L i := (mem_wchart_oneTerm 0).2 hi
    exact (congrArg (gs (𝟙 X) y _) (hd i)).trans ((gs_sub _ y _ hi' _ _).trans (sub_eq_zero.2 (e y i hy hi')))
  have hm' : ∀ j, fn (θ n hn s) j ^ m * fn d j = 0 := hm
  have h₁ : 1 ≤ n * (m + 1) := Nat.mul_pos hn (Nat.succ_pos m)
  obtain ⟨u, hu, hu'⟩ := h.exists_pow hn s m _ h₁ rfl
  obtain ⟨p, hp, hp'⟩ := h.exists_mul h₁ hk (h₁.trans (Nat.le_add_right _ k)) rfl u a
  obtain ⟨q, hq, hq'⟩ := h.exists_mul h₁ hk (h₁.trans (Nat.le_add_right _ k)) rfl u b
  obtain rfl : p = q := (θ _ (h₁.trans (Nat.le_add_right _ k))).injective (DVR.SecOps.sec_ext fun i : Fin 1 → L.ι => by
    refine (hp' i).trans (Eq.trans ?_ (hq' i).symm)
    have := hm' i
    rw [hd] at this
    rw [hu']
    linear_combination fn (θ n hn s) i * this)
  exact ((mem_iff u (𝟙 X') x hj).1 (mem_pow hu hx)).mul_left_cancel
    ((sv_mul hp (𝟙 X') x hj).symm.trans (sv_mul hq (𝟙 X') x hj))
end PresMul
end GlobalTheory.SecRingIso
