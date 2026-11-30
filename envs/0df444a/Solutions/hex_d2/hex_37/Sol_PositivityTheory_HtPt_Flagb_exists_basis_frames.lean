-- Prove2me | solution 1 for PositivityTheory.HtPt.Flagb.exists_basis_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:28:08.765761+00:00
-- url     : https://prove2.me/submissions/94842a6b-89af-45e5-b756-263d80fccdaa

import Mathlib
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_cb.hex_30.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FlagbAlg
import Theorems.hex_5f.hex_94.Thm_PositivityTheory_HtPt_Flagb_map_smul_alg
import Theorems.hex_db.hex_e8.Thm_PositivityTheory_HtPt_Flagb_exists_basis
import Theorems.hex_78.hex_d0.Thm_PositivityTheory_HtPt_Flagb_vanish_step
import Theorems.hex_c4.hex_cc.Thm_PositivityTheory_HtPt_Flagb_flagStep_top
import Theorems.hex_2b.hex_5c.Thm_GlobalTheory_CompanionTheory_Ar_FlagGrGen_exists_coord


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Flagb
open GlobalTheory.CompanionTheory.Ar
variable {o Ω L : Type} [CommRing o] [Field Ω] [Algebra o Ω] {A : Subalgebra o Ω} [AddCommGroup L] [Module Ω L]
namespace PositivityTheory.HtPt.Flagb
theorem _root_.solution (P : L →ₗ[Ω] L) {r : ℕ} (b₀ : Fin r → L)
    (hP : ∀ e, P e ∈ Submodule.span Ω (Set.range b₀)) (hP' : ∀ e ∈ Submodule.span Ω (Set.range b₀), P e = e)
    (N : Submodule A (Module.Dual Ω L)) (hN : ∀ w ∈ N, w ∘ₗ P = w) (d : Ω) (hd : d ≠ 0) (g : Fin r → Ω)
    (hg : ∀ i, g i ≠ 0) (h : ∀ m : Ideal A, m.IsMaximal → LocFrame m P b₀ N d g) :
    ∃ n : Module.Basis (Fin r) A N, ∀ i, (∀ j < i, (n i).1 (b₀ j) = 0) ∧ (n i).1 (b₀ i) = (d * g i)⁻¹ := by
  refine exists_basis (Ω := Ω) Subtype.val_injective N (fun j => Module.Dual.eval Ω L (b₀ j)) (fun i => (d * g i)⁻¹)
    (fun i => inv_ne_zero (mul_ne_zero hd (hg i))) ?_ ?_ ?_
  · intro w hw h0
    rw [← hN w hw]
    ext e
    have := (vanish_step b₀ r w).2 (fun j _ => h0 j) (P e) (by rw [flagStep_top]; exact hP e)
    simpa using this
  · intro m hm i
    obtain ⟨R, hR, b, hb, hF, hτ, -, h2⟩ := h m hm
    obtain ⟨τ, hτ, h3, -, hτ0⟩ := hτ i
    obtain ⟨φ, h1, h0⟩ := FlagGrGen.exists_coord hb i
    have hbP : ∀ j, P (b j) = b j := fun j => hP' _ (by
      rw [← flagStep_top, ← hF, flagStep_top]; exact Submodule.subset_span ⟨j, rfl⟩)
    have hPP : P ∘ₗ P = P := LinearMap.ext fun e => hP' _ (hP e)
    let w : Module.Dual Ω L := (d⁻¹ * (τ / g i)) • (φ ∘ₗ P)
    have hw : ∀ j, w (b j) = d⁻¹ * (τ / g i) * φ (b j) := fun j => by simp [w, hbP]
    obtain ⟨s, hs, hsw⟩ := h2 w (by rw [LinearMap.smul_comp, LinearMap.comp_assoc, hPP]) fun j => by
      rw [hw]
      by_cases hj : j = i
      · rw [hj, h1, mul_one, mul_inv_cancel_left₀ hd]; exact h3
      · rw [h0 j hj, mul_zero, mul_zero]; exact R.zero_mem
    have hv : ∀ e ∈ flagStep Ω b₀ i, w e = 0 := by
      rw [← hF, vanish_step]
      intro j hj
      rw [hw, h0 j (fun e => by simp [e] at hj), mul_zero]
    refine ⟨s, hs, s • w, hsw, fun j hj => ?_, ?_⟩
    · refine (map_smul_alg _ s w).trans ?_
      rw [Module.Dual.eval_apply, (vanish_step b₀ i w).1 hv j hj, mul_zero]
    · refine (map_smul_alg _ s w).trans ?_
      rw [Module.Dual.eval_apply]
      congr 1
      have := hv _ hτ
      rw [map_sub, map_smul, hw, h1, smul_eq_mul, sub_eq_zero] at this
      have hg' := hg i
      apply mul_left_cancel₀ hτ0
      rw [← this]; field_simp
  · intro m hm i n hn h0
    obtain ⟨R, hR, b, hb, hF, hτ, h1, -⟩ := h m hm
    obtain ⟨τ, hτ, -, h3, hτ0⟩ := hτ i
    have hv := (vanish_step b₀ i n).2 (fun j hj => h0 j hj) _ hτ
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hv
    obtain ⟨s, hs, a, ha⟩ := hR _ (R.mul_mem (h1 n hn i) h3)
    refine ⟨s, hs, a, ?_⟩
    have hg' := hg i
    rw [← ha, hv, Module.Dual.eval_apply]
    field_simp
end PositivityTheory.HtPt.Flagb
