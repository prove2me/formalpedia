-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OntoForms.formLaws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:55:10.008802+00:00
-- url     : https://prove2.me/submissions/a48f3e6f-d157-4a1e-bce9-1162d00e7edd

import Mathlib
import Definitions.hex_e8.hex_c0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormLaws
import Definitions.hex_02.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OntoFormLaws
import Theorems.hex_5d.hex_3a.Thm_GlobalTheory_CompanionTheory_OntoForms_mem_of_map_eq_zero
import Theorems.hex_1c.hex_8f.Thm_GlobalTheory_CompanionTheory_OntoForms_span_forms
import Theorems.hex_e1.hex_b1.Thm_GlobalTheory_CompanionTheory_OntoForms_smul_mem_relOm
import Theorems.hex_4d.hex_ac.Thm_GlobalTheory_CompanionTheory_OntoForms_iota_mem_relOm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison.Onto
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OntoForms
open exteriorPower
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] {a : ℕ}
namespace GlobalTheory.CompanionTheory.OntoForms
theorem _root_.solution : FormLaws := by
  intro K A B _ _ _ _ _ a
  refine ⟨span_forms K A a, fun φ => ?_⟩
  letI : Algebra A B := φ.toRingHom.toAlgebra
  haveI : IsScalarTower K A B := IsScalarTower.of_algHom φ
  let T : Om K A a →ₗ[A] Om K B a := exteriorPower.alternatingMapLinearEquiv
    { ((exteriorPower.ιMulti B a (M := Ω[B⁄K])).toMultilinearMap.restrictScalars A).compLinearMap
        fun _ => KaehlerDifferential.map K K A B with
      map_eq_zero_of_eq' := fun v i j h hij =>
        (exteriorPower.ιMulti B a (M := Ω[B⁄K])).map_eq_zero_of_eq
          (fun k => KaehlerDifferential.map K K A B (v k)) (congrArg _ h) hij }
  have hTo : ∀ ω, omMap φ a ω = T ω := fun _ => rfl
  have hT : ∀ v, T (ιMulti A a v) = ιMulti B a fun k => KaehlerDifferential.map K K A B (v k) :=
    fun v => alternatingMapLinearEquiv_apply_ιMulti _ _
  have hφ : ∀ x, algebraMap A B x = φ x := fun _ => rfl
  have hs : Function.Surjective φ → Function.Surjective (algebraMap A B) := fun h => h
  have h2 : ∀ g₀ (g : Fin a → A), omMap φ a (form K g₀ g) = form K (φ g₀) fun k => φ (g k) := by
    intro g₀ g
    have e : (fun k => KaehlerDifferential.map K K A B (KaehlerDifferential.D K A (g k))) =
        fun k => KaehlerDifferential.D K B (φ (g k)) :=
      funext fun k => KaehlerDifferential.map_D K K A B (g k)
    rw [hTo]
    unfold form
    rw [map_smul, hT, e, ← hφ g₀, algebraMap_smul]
  have h3 : ∀ (c : A) ω, omMap φ a (c • ω) = φ c • omMap φ a ω := by
    intro c ω
    rw [hTo, hTo, map_smul, ← hφ c, algebraMap_smul]
  refine ⟨h2, h3, fun hsurj => ⟨?_, fun ω => ⟨fun h0 => ?_, fun hω => ?_⟩⟩⟩
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← span_forms K B a, Submodule.span_le]
    rintro _ ⟨g₀, g, rfl⟩
    obtain ⟨c₀, rfl⟩ := hsurj g₀
    choose c hc using fun k => hsurj (g k)
    refine ⟨form K c₀ c, ?_⟩
    rw [h2]
    simp only [hc]
  · exact mem_of_map_eq_zero (hs hsurj) (KaehlerDifferential.map K K A B)
      (KaehlerDifferential.map_surjective_of_surjective K K A B (hs hsurj)) a _
      (fun v k hv => iota_mem_relOm (hs hsurj) _ (fun c hc => RingHom.mem_ker.mpr hc) v k hv)
      (fun c hc ω => smul_mem_relOm _ (RingHom.mem_ker.mpr hc) ω) T hT ω h0
  · induction hω using Submodule.span_induction with
    | mem x h =>
      obtain ⟨g₀, g, h, rfl⟩ := h
      rw [h2]
      rcases h with h | ⟨k, hk⟩
      · rw [RingHom.mem_ker.mp h]; simp [form]
      · have hk' : φ (g k) = 0 := RingHom.mem_ker.mp hk
        unfold form
        rw [(ιMulti B a (M := Ω[B⁄K])).map_coord_zero k (by simp [hk']), smul_zero]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [h3, hx, smul_zero]
end GlobalTheory.CompanionTheory.OntoForms
