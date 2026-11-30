-- Prove2me | solution 1 for GlobalTheory.SBRestrict.eq_SB_of_restrict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:54:29.672128+00:00
-- url     : https://prove2.me/submissions/ec35f3c4-891f-42da-9923-e19b3b9ec148

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
import Definitions.hex_b2.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSubmoduleSupportClosed
import Theorems.hex_90.hex_96.Thm_GlobalTheory_SBRestrict_proj_ext
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_SBRestrict_ext_proj
import Theorems.hex_52.hex_cd.Thm_GlobalTheory_SBRestrict_ext_mem
import Theorems.hex_7a.hex_5a.Thm_GlobalTheory_SBRestrict_ext_add
import Theorems.hex_b2.hex_a1.Thm_GlobalTheory_SBRestrict_pair_ext
import Theorems.hex_17.hex_e4.Thm_GlobalTheory_SBRestrict_continuous_ext
import Theorems.hex_21.hex_11.Thm_GlobalTheory_SBRestrict_continuous_proj
import Theorems.hex_f3.hex_1e.Thm_GlobalTheory_IrredSB_sb_irreducible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix Topology
noncomputable section
open GlobalTheory GlobalTheory.SBRestrict
open Classical
namespace GlobalTheory.SBRestrict
theorem _root_.solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k]
    {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] (ψ0 : AddChar k ℂ), Continuous ψ0 →
    (∀ x : k, ‖ψ0 x‖ = 1) → ψ0 ≠ 1 → ∀ (I : Set (Y × Y')) (S : Submodule ℂ (Matrix Y Y' k → ℂ)),
    S ≤ GlobalTheory.WeilM.SB (Matrix Y Y' k) →
    (∀ φ ∈ GlobalTheory.WeilM.SB (Matrix Y Y' k), (∀ t : Matrix Y Y' k, (∀ r q, (r, q) ∈ I → t r q = 0) → φ t = 0) → φ ∈ S) →
    (∀ x : Matrix Y Y' k, (∀ r q, (r, q) ∈ I → x r q = 0) → ∀ φ ∈ S, (fun t => φ (t + x)) ∈ S) →
    (∀ z : Matrix Y Y' k, ∀ φ ∈ S, (fun t => ψ0 (∑ r, ∑ q, t r q * z r q) * φ t) ∈ S) →
    ∀ φ₀ ∈ S, ∀ t₀ : Matrix Y Y' k, (∀ r q, (r, q) ∈ I → t₀ r q = 0) → φ₀ t₀ ≠ 0 → S = GlobalTheory.WeilM.SB (Matrix Y Y' k) := by
  intro k _ _ _ _ _ Y Y' _ _ _ _ ψ0 hc h1 hne I S hS hV hT hM φ₀ hφ₀ t₀ ht₀ hne₀
  let ψk : AddChar k Circle :=
    { toFun := fun x => ⟨ψ0 x, mem_sphere_zero_iff_norm.2 (h1 x)⟩
      map_zero_eq_one' := Circle.ext (by simp)
      map_add_eq_mul' := fun a b => Circle.ext (AddChar.map_add_eq_mul ψ0 a b) }
  have hψv : ∀ x, (ψk x : ℂ) = ψ0 x := fun _ => rfl
  have hψc : Continuous ψk := Continuous.subtype_mk hc _
  have hψ1 : ψk ≠ 1 := fun h => hne (AddChar.ext _ _ (fun x => by
    have := congrArg (fun χ : AddChar k Circle => (χ x : ℂ)) h
    simpa [hψv] using this))
  let res : (Matrix Y Y' k → ℂ) →ₗ[ℂ] (Matrix {p : Y × Y' // p ∉ I} Unit k → ℂ) :=
    LinearMap.funLeft ℂ ℂ (ext I)
  have hres_apply : ∀ φ s, res φ s = φ (ext I s) := fun _ _ => rfl
  have hres : ∀ φ ∈ GlobalTheory.WeilM.SB (Matrix Y Y' k), res φ ∈ GlobalTheory.WeilM.SB (Matrix {p : Y × Y' // p ∉ I} Unit k) := by
    intro φ hφ
    refine ⟨hφ.1.comp_continuous (continuous_ext I),
      HasCompactSupport.intro (hφ.2.isCompact.image (continuous_proj I)) fun s hs => ?_⟩
    rw [hres_apply]
    exact image_eq_zero_of_notMem_tsupport fun h => hs ⟨_, h, proj_ext I s⟩
  have hTeq : S.map res = GlobalTheory.SplitWeil.SB (Matrix {p : Y × Y' // p ∉ I} Unit k) := by
    refine GlobalTheory.IrredSB.sb_irreducible k {p : Y × Y' // p ∉ I} Unit ψk hψc hψ1 (S.map res) ?_ ?_ ?_
      (res φ₀) ⟨φ₀, hφ₀, rfl⟩ ?_
    · rintro _ ⟨φ, hφ, rfl⟩
      exact hres φ (hS hφ)
    · rintro _ ⟨φ, hφ, rfl⟩ x -
      refine ⟨fun t => φ (t + ext I x), hT (ext I x) (ext_mem I x) φ hφ, ?_⟩
      funext s
      simp only [hres_apply, ext_add]
    · rintro _ ⟨φ, hφ, rfl⟩ b -
      refine ⟨_, hM (ext I b) φ hφ, ?_⟩
      funext s
      simp only [hres_apply, hψv]
      rw [pair_ext]
    · intro h
      have := congrFun h (proj I t₀)
      rw [hres_apply, ext_proj I t₀ ht₀] at this
      exact hne₀ this
  refine le_antisymm hS fun φ hφ => ?_
  obtain ⟨s, hs, hse⟩ : res φ ∈ S.map res := hTeq ▸ hres φ hφ
  have hd : φ - s ∈ S := hV _ (sub_mem hφ (hS hs)) fun t ht => by
    have := congrFun hse (proj I t)
    rw [hres_apply, hres_apply, ext_proj I t ht] at this
    simp [this]
  simpa using add_mem hd hs
end GlobalTheory.SBRestrict
