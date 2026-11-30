-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.CP.exists_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:32:46.105177+00:00
-- url     : https://prove2.me/submissions/20d13db2-adf2-4dd3-912d-62e107a0b113

import Definitions.hex_47.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_EvenOfNorm
import Definitions.hex_1f.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_ExistsFrame
import Theorems.hex_f9.hex_09.Thm_UpperTheory_V_Z_Sym_Loc_CP_exists_unit
import Theorems.hex_cc.hex_32.Thm_UpperTheory_V_Z_Sym_Loc_CP_not_span_two
import Theorems.hex_e2.hex_a6.Thm_UpperTheory_V_Z_Sym_Loc_IsLoc_nm_unit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.CP
open IsLocalRing
variable {O K V : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] {Δ : K}
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V] {B : V →ₗ[K] V →ₗ[K] K} {S : Submodule O V}
namespace UpperTheory.V.Z.Sym.Loc.CP
theorem _root_.solution (L : IsLoc O Δ) (h3 : Module.finrank K V = 3) (hB : ∀ x y, B x y = B y x) (hf : S.FG)
    (hd : ∀ y, y ∈ S ↔ ∀ x ∈ S, B x y ∈ (algebraMap O K).range) :
    ∃ e ∈ S, ∃ f ∈ S, ∃ h ∈ S, ∃ η : Oˣ, B e e = 0 ∧ B f f = 0 ∧ B e f = 1 ∧ B e h = 0 ∧ B f h = 0 ∧ B h h = algebraMap O K η ∧
      ∀ v ∈ S, ∃ a b c : O, v = a • e + b • f + c • h := by
  haveI := L.frac
  have sm : ∀ (a : O) (x : V), algebraMap O K a • x = a • x := fun a x => algebraMap_smul K a x
  have un : ∀ u : Oˣ, algebraMap O K u ≠ 0 := fun u => (u.isUnit.map _).ne_zero
  have iv : ∀ u : Oˣ, (algebraMap O K u)⁻¹ = algebraMap O K (u⁻¹ : Oˣ) := fun u =>
    inv_eq_of_mul_eq_one_right (by rw [← map_mul, Units.mul_inv, map_one])
  have pm : ∀ (e : V) (u : Oˣ), e ∈ S → ∀ x ∈ S, ∀ g ∈ S, ((algebraMap O K u)⁻¹ * B e x) • g ∈ S := fun e u he x hx g hg => by
    obtain ⟨a, ha⟩ := (hd x).1 hx e he
    rw [iv, ← ha, ← map_mul, sm]; exact S.smul_mem _ hg
  obtain ⟨e₁, m₁, -, u₁, q₁⟩ := exists_unit L hB hf hd LinearMap.id (fun _ h => h) (fun _ => rfl) (fun _ _ => rfl) fun h =>
    not_span_two h3 0 0 fun x => ⟨0, 0, by simpa using LinearMap.congr_fun h x⟩
  let P₂ : V →ₗ[K] V := LinearMap.id - ((algebraMap O K u₁)⁻¹ • B e₁).smulRight e₁
  have a₂ : ∀ x, P₂ x = x - ((algebraMap O K u₁)⁻¹ * B e₁ x) • e₁ := fun x => rfl
  have o₂ : ∀ x, B e₁ (P₂ x) = 0 := fun x => by rw [a₂, map_sub, map_smul, q₁, smul_eq_mul]; field_simp [un u₁]; ring
  obtain ⟨e₂, m₂, p₂, u₂, q₂⟩ := exists_unit L hB hf hd P₂ (fun x hx => sub_mem hx (pm e₁ u₁ m₁ x hx _ m₁))
    (fun x => by rw [a₂ (P₂ x), o₂]; simp) (fun x y => by rw [a₂ x, LinearMap.map_sub₂, LinearMap.map_smul₂, o₂]; simp) fun h =>
    not_span_two h3 e₁ 0 fun x => ⟨_, 0, by simpa [a₂, sub_eq_zero] using LinearMap.congr_fun h x⟩
  have b12 : B e₁ e₂ = 0 := p₂ ▸ o₂ e₂
  have b21 : B e₂ e₁ = 0 := hB _ _ ▸ b12
  let P₃ : V →ₗ[K] V := P₂ - ((algebraMap O K u₂)⁻¹ • B e₂).smulRight e₂
  have a₃ : ∀ x, P₃ x = x - ((algebraMap O K u₁)⁻¹ * B e₁ x) • e₁ - ((algebraMap O K u₂)⁻¹ * B e₂ x) • e₂ := fun x => rfl
  have o₃ : ∀ x, B e₁ (P₃ x) = 0 := fun x => by simp only [a₃, map_sub, map_smul, q₁, b12, smul_eq_mul]; field_simp [un u₁]; ring
  have o₃' : ∀ x, B e₂ (P₃ x) = 0 := fun x => by simp only [a₃, map_sub, map_smul, q₂, b21, smul_eq_mul]; field_simp [un u₂]; ring
  obtain ⟨e₃, m₃, p₃, u₃, q₃⟩ := exists_unit L hB hf hd P₃ (fun x hx => sub_mem (sub_mem hx (pm e₁ u₁ m₁ x hx _ m₁)) (pm e₂ u₂ m₂ x hx _ m₂))
    (fun x => by rw [a₃ (P₃ x), o₃, o₃']; simp)
    (fun x y => by rw [a₃ x, LinearMap.map_sub₂, LinearMap.map_sub₂, LinearMap.map_smul₂, LinearMap.map_smul₂, o₃, o₃']; simp) fun h =>
    not_span_two h3 e₁ e₂ fun x => ⟨_, _, by
      have := LinearMap.congr_fun h x
      rw [a₃, sub_sub, LinearMap.zero_apply, sub_eq_zero] at this
      exact this⟩
  have b13 : B e₁ e₃ = 0 := p₃ ▸ o₃ e₃
  have b23 : B e₂ e₃ = 0 := p₃ ▸ o₃' e₃
  have b31 : B e₃ e₁ = 0 := hB _ _ ▸ b13
  have b32 : B e₃ e₂ = 0 := hB _ _ ▸ b23
  obtain ⟨a, b, hab⟩ := L.nm_unit (-(u₂ * u₁⁻¹)) (-(u₃ * u₁⁻¹))
  have hab' : algebraMap O K u₁ * algebraMap O K a ^ 2 + algebraMap O K u₂ * algebraMap O K b ^ 2 + algebraMap O K u₃ = 0 := by
    have := congrArg (algebraMap O K) hab
    simp only [Units.val_neg, Units.val_mul, map_sub, map_mul, map_neg, map_pow, ← iv] at this
    have h1 := un u₁
    field_simp at this
    linear_combination this
  let t : Oˣ := L.two.unit * u₃
  have ht : algebraMap O K t = 2 * algebraMap O K u₃ := by simp [t, map_ofNat]
  have h2 : (2 : K) ≠ 0 := fun h => un t (by rw [ht, h, zero_mul])
  set A := algebraMap O K a with hA
  set C := algebraMap O K b with hC
  let e := A • e₁ + C • e₂ + e₃
  let f := (algebraMap O K t)⁻¹ • (e₃ - A • e₁ - C • e₂)
  let h := (algebraMap O K u₂ * C) • e₁ - (algebraMap O K u₁ * A) • e₂
  have me : e ∈ S := add_mem (add_mem (by rw [hA, sm]; exact S.smul_mem _ m₁) (by rw [hC, sm]; exact S.smul_mem _ m₂)) m₃
  have mf : f ∈ S := by
    simp only [f]
    rw [iv, sm]
    exact S.smul_mem _ (sub_mem (sub_mem m₃ (by rw [hA, sm]; exact S.smul_mem _ m₁)) (by rw [hC, sm]; exact S.smul_mem _ m₂))
  have mh : h ∈ S := sub_mem (by rw [hC, ← map_mul, sm]; exact S.smul_mem _ m₁) (by rw [hA, ← map_mul, sm]; exact S.smul_mem _ m₂)
  have n₃ := un u₃
  have g1 : B e e = 0 := by simp [e, q₁, q₂, q₃, b12, b21, b13, b31, b23, b32]; linear_combination hab'
  have g2 : B f f = 0 := by
    simp [f, q₁, q₂, q₃, b12, b21, b13, b31, b23, b32, ht]
    field_simp
    first | linear_combination hab' | (right; right; linear_combination hab') | (simp [h2, n₃]; linear_combination hab')
  have g3 : B e f = 1 := by simp [e, f, q₁, q₂, q₃, b12, b21, b13, b31, b23, b32, ht]; field_simp; linear_combination -hab'
  have g4 : B e h = 0 := by simp [e, h, q₁, q₂, q₃, b12, b21, b13, b31, b23, b32]; ring
  have g5 : B f h = 0 := by
    simp only [f, h, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, q₁, q₂, b12, b21, b31, b32]; ring
  have g6 : B h h = algebraMap O K (-(u₁ * u₂ * u₃) : Oˣ) := by
    simp [h, q₁, q₂, q₃, b12, b21]; linear_combination (algebraMap O K u₁ * algebraMap O K u₂) * hab'
  refine ⟨e, me, f, mf, h, mh, _, g1, g2, g3, g4, g5, g6, fun v hv => ?_⟩
  set η : Oˣ := -(u₁ * u₂ * u₃)
  have g3' : B f e = 1 := hB _ _ ▸ g3
  have g4' : B h e = 0 := hB _ _ ▸ g4
  have g5' : B h f = 0 := hB _ _ ▸ g5
  have li : LinearIndependent K ![e, f, h] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    have k1 := congrArg (B f) hg
    have k2 := congrArg (B e) hg
    have k3 := congrArg (B h) hg
    simp [g1, g2, g3, g4, g5, g6, g3', g4', g5', un η] at k1 k2 k3
    intro i; fin_cases i <;> assumption
  have sp := li.span_eq_top_of_card_eq_finrank (by simp [h3])
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (sp ▸ Submodule.mem_top : v ∈ Submodule.span K (Set.range ![e, f, h]))
  rw [Fin.sum_univ_three] at hg
  obtain ⟨x, hx⟩ := (hd v).1 hv f mf
  obtain ⟨y, hy⟩ := (hd v).1 hv e me
  obtain ⟨z, hz⟩ := (hd v).1 hv h mh
  rw [← hg] at hx hy hz
  simp [g1, g2, g3, g4, g5, g6, g3', g4', g5'] at hx hy hz
  refine ⟨x, y, z * (η⁻¹ : Oˣ), ?_⟩
  rw [← sm, ← sm, ← sm, map_mul, hx, hy, hz, ← iv, mul_inv_cancel_right₀ (un η)]
  exact hg.symm
end UpperTheory.V.Z.Sym.Loc.CP
