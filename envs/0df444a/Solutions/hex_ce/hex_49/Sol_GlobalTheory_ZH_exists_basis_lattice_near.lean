-- Prove2me | solution 1 for GlobalTheory.ZH.exists_basis_lattice_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:00:30.25696+00:00
-- url     : https://prove2.me/submissions/34ff48ab-a685-4999-88a2-4487cccf75f6

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_e9.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisAdaptedToIdempotents
import Definitions.hex_28.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisLatticeNear
import Theorems.hex_cd.hex_86.Thm_GlobalTheory_ZH_FreeNear_finite_char
import Theorems.hex_c9.hex_75.Thm_GlobalTheory_ZH_FreeNear_proj_orthogonal
import Theorems.hex_46.hex_5a.Thm_GlobalTheory_ZH_FreeNear_exists_opens_span_eq
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_ZH_RatModel_IsHom_div
import Theorems.hex_24.hex_72.Thm_GlobalTheory_ZH_exists_basis_adapted_to_idempotents


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory GlobalTheory.ZH
open FreeNear
namespace GlobalTheory.ZH
theorem _root_.solution :
    ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (M : RatModel o Ω) (U₀ : M.Z.Opens), S.admitted M U₀ → ((∀ ξ : M.Z, S.IsoFree (S.TT M ξ) ∧ S.perp (S.TT M ξ) = S.HH M ξ) ∧ (∀ ξ z : M.Z, ξ ⤳ z → S.supI M z ⊆ S.supI M ξ) ∧ (∀ ξ ∈ U₀, S.TT M ξ = ⊥) ∧ (∀ (ξ : M.Z) (W : M.Z.Opens), ξ ∈ W → ∃ x ∈ W, IsClosed ({x} : Set M.Z) ∧ ξ ⤳ x ∧ S.supI M x = S.supI M ξ)) → (∀ (ξ : M.Z) (c : S.TT M ξ →+ ZMod S.N), S.FF (S.TT M ξ) c ≠ 0) → (∀ z : M.Z, ∃ (b : Matrix S.J S.J Ω) (W : M.Z.Opens), z ∈ W ∧ b.det ≠ 0 ∧ ∀ x ∈ W, Submodule.span (M.O x) {v | ∃ (c : S.TT M z →+ ZMod S.N) (k : _) (x₀ : S.Gam) (i : S.J), M.Div (S.FF (S.TT M z) c) k z ∧ x₀ ∈ S.supI M z ∧ v = fun j => S.th x₀ / S.FF _ c k * algebraMap o Ω (S.proj _ c j i)} = Submodule.span (M.O x) (Set.range b)) := by
  intro o Ω _ _ _ hA S M U₀ hAdm h0 hne z
  haveI : IsDomain o := hA.inj.isDomain
  have hT := (h0.1 z).1
  haveI := finite_char S (S.TT M z)
  haveI := Fintype.ofFinite (S.TT M z →+ ZMod S.N)
  obtain ⟨hmul, hsum⟩ := proj_orthogonal S _ hT
  obtain ⟨x₁, hx₁⟩ := hAdm.1.div z
  choose k₁ hk₁ using fun c => hAdm.2 _ c hT (hne z c) z
  obtain ⟨κ, col, hdet, hspan⟩ := exists_basis_adapted_to_idempotents (M.O z) S.J (S.TT M z →+ ZMod S.N)
    (fun c => (algebraMap o (M.O z)).mapMatrix (S.proj _ c))
    (fun c c' => by
      rw [← map_mul, hmul]
      split_ifs <;> simp)
    (by rw [← map_sum, hsum, map_one])
  let f : (S.TT M z →+ ZMod S.N) → Ω := fun c => S.th x₁ / S.FF _ c (k₁ c)
  have hf : ∀ c, f c ≠ 0 := fun c => div_ne_zero hx₁.1 (hk₁ c).1
  let b : Matrix S.J S.J Ω := Matrix.of fun i j => f (κ i) * algebraMap o Ω (S.proj _ (κ i) j (col i))
  have hb : b.det ≠ 0 := by
    have h1 := (hdet.map (algebraMap (M.O z) Ω)).ne_zero
    rw [RingHom.map_det] at h1
    have h2 := Matrix.det_mul_column (fun i => f (κ i))
      (Matrix.of fun i j => algebraMap o Ω (S.proj _ (κ i) j (col i)))
    change b.det = _ at h2
    rw [h2]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => hf _) h1
  suffices h : ∃ W : M.Z.Opens, z ∈ W ∧ ∀ x ∈ W, _ = Submodule.span (M.O x) (Set.range b) by
    obtain ⟨W, hz, hW⟩ := h
    exact ⟨b, W, hz, hb, hW⟩
  refine exists_opens_span_eq M b _ ?_ ?_ z ?_
  · refine (Set.finite_range fun q : (S.TT M z →+ ZMod S.N) × (S.J × (S.TT M z → ZMod ((S.r * S.N) ^ 2))) ×
      S.Gam × S.J => fun j => S.th q.2.2.1 / S.FF _ q.1 q.2.1 * algebraMap o Ω (S.proj _ q.1 j q.2.2.2)).subset ?_
    rintro _ ⟨c, k, x₀, i, -, -, rfl⟩
    exact ⟨(c, k, x₀, i), rfl⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨κ i, k₁ _, x₁, col i, hk₁ _, hx₁, rfl⟩
  · rintro _ ⟨c, k, x₀, i, hk, -, rfl⟩
    have h1 : ∀ w ∈ Submodule.span (M.O z) {v : S.J → M.O z | ∃ i, κ i = c ∧
        v = fun j => (algebraMap o (M.O z)).mapMatrix (S.proj _ c) j (col i)},
        (fun j => f c * (w j : Ω)) ∈ Submodule.span (M.O z) (Set.range b) := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem _ h' =>
        obtain ⟨i', rfl, rfl⟩ := h'
        exact Submodule.subset_span ⟨i', rfl⟩
      | zero =>
        convert Submodule.zero_mem (Submodule.span (M.O z) (Set.range b)) using 1
        funext j
        simp
      | add a a' _ _ ha ha' =>
        convert Submodule.add_mem _ ha ha' using 1
        funext j
        simp [mul_add]
      | smul s a _ ha =>
        convert Submodule.smul_mem _ s ha using 1
        funext j
        simp [Subalgebra.smul_def, mul_left_comm]
    have h2 := h1 _ ((hspan c).le (Submodule.subset_span ⟨i, rfl⟩))
    convert Submodule.smul_mem _ (⟨_, mul_mem (hx₁.2 x₀) (hk.2 (k₁ c))⟩ : M.O z) h2 using 1
    funext j
    have := hx₁.1
    have := (hk₁ c).1
    change _ = S.th x₀ / S.th x₁ * (S.FF _ c (k₁ c) / S.FF _ c k) *
      (S.th x₁ / S.FF _ c (k₁ c) * algebraMap o Ω (S.proj _ c j i))
    field_simp
end GlobalTheory.ZH
