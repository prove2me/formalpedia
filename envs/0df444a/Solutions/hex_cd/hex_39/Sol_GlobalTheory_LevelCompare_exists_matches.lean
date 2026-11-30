-- Prove2me | solution 1 for GlobalTheory.LevelCompare.exists_matches
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:11:25.638171+00:00
-- url     : https://prove2.me/submissions/e7a861c2-a5e5-4e83-9417-ce9c14d3e7ab

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_ee.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_RelativeGroupHatForm
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_d5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SimilitudesCorrespond
import Theorems.hex_de.hex_c2.Thm_GlobalTheory_LevelCompare_zhat_ext
import Theorems.hex_75.hex_f8.Thm_GlobalTheory_LevelCompare_exists_zhat
import Theorems.hex_a0.hex_2d.Thm_GlobalTheory_LevelCompare_map_mem_mulSub
import Theorems.hex_f6.hex_85.Thm_GlobalTheory_LevelCompare_mem_of_tmul
import Theorems.hex_16.hex_61.Thm_GlobalTheory_LevelCompare_hatMul_tmul
import Theorems.hex_c3.hex_03.Thm_GlobalTheory_LevelCompare_hatForm_tmul
import Theorems.hex_78.hex_b7.Thm_GlobalTheory_LevelCompare_red_hatForm
import Theorems.hex_1a.hex_2c.Thm_GlobalTheory_LevelCompare_endo_ext
import Theorems.hex_60.hex_21.Thm_GlobalTheory_LevelCompare_exists_endo
import Theorems.hex_62.hex_48.Thm_GlobalTheory_LevelCompare_comp_eq_id
import Theorems.hex_3e.hex_f1.Thm_GlobalTheory_SimAlg_dvd_mult_tower
import Theorems.hex_f0.hex_b5.Thm_GlobalTheory_SimAlg_exists_form_eq_one
import Theorems.hex_7c.hex_86.Thm_GlobalTheory_SimAlg_exists_inv
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.RelativeGroupHatForm
open scoped TensorProduct
open GlobalTheory GlobalTheory.LevelCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
namespace GlobalTheory.LevelCompare
theorem _root_.solution (hpq : 1 ≤ D.p + D.q) (g : Sim D) :
    ∃ (u : Lhat D ≃ₗ[Zhat] Lhat D) (ν : Zhatˣ), Matches g u ∧ IsSimil u ν ∧ ∀ n, Zhat.red n ν = g.ν n := by
  obtain ⟨a₀, b₀, hab⟩ := SimAlg.exists_form_eq_one hpq
  obtain ⟨g', hg'⟩ := SimAlg.exists_inv g hab
  obtain ⟨φ, hφ⟩ := exists_endo g.f g.tower
  obtain ⟨φ', hφ'⟩ := exists_endo g'.f g'.tower
  have hz : ∀ g : Sim D, ∃ z : Zhat, ∀ n : ℕ+, Zhat.red n z = g.ν n := fun g =>
    exists_zhat (fun n => g.ν n) fun m n ⟨d, hd⟩ => by
      have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hd)
      rw [hd]
      exact SimAlg.dvd_mult_tower g m.2 hd0 hab
  obtain ⟨z, hz₁⟩ := hz g
  obtain ⟨z', hz₂⟩ := hz g'
  have hzz : z * z' = 1 := zhat_ext fun n => by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (hg' n n.2).2
    rw [map_mul, hz₁, hz₂, map_one, ← sub_eq_zero]
    exact_mod_cast this
  refine ⟨LinearEquiv.ofLinear φ φ' (comp_eq_id hφ hφ' fun n hn a => ((hg' n hn).1 a).2)
    (comp_eq_id hφ' hφ fun n hn a => ((hg' n hn).1 a).1), Units.mkOfMulEqOne z z' hzz, hφ, ⟨fun c x => ?_, ?_⟩, hz₁⟩
  · refine LinearMap.congr_fun (endo_ext (φ := φ ∘ₗ hatMul D c) (ψ := hatMul D c ∘ₗ φ) fun n hn a => ?_) x
    convert Submodule.sub_mem _ (hφ n hn (c • a)) (map_mem_mulSub (hatMul D c) (hφ n hn a)) using 1
    simp [hatMul_tmul]
  · intro x y
    have := mem_of_tmul ⊥ ((hatForm D).compl₁₂ φ φ - z • hatForm D) (fun a => (Submodule.mem_bot _).2
      (LinearMap.ext fun y => (Submodule.mem_bot _).1 (mem_of_tmul ⊥ _ (fun b => (Submodule.mem_bot _).2 (by
        refine zhat_ext fun n => ?_
        have h1 := red_hatForm (hφ n n.2 a) (hφ n n.2 b)
        have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (g.mult n n.2 a b)
        simp only [LinearMap.sub_apply, LinearMap.compl₁₂_apply, LinearMap.smul_apply, smul_eq_mul, map_sub, map_mul,
          h1, hz₁, hatForm_tmul, map_intCast, map_zero]
        exact_mod_cast h2)) y))) x
    have h3 := LinearMap.congr_fun ((Submodule.mem_bot _).1 this) y
    exact sub_eq_zero.1 h3
end GlobalTheory.LevelCompare
