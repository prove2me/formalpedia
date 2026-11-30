-- Prove2me | solution 1 for GlobalTheory.inv_mulVec_coord_eq_zero_of_adapted_columns_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T03:41:07.953004+00:00
-- url     : https://prove2.me/submissions/74cdd25d-e58b-4f79-baf8-f14ecb041e1b

import Mathlib
import Definitions.hex_dd.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentSeriesAdaptedBasisCoordsVanishBeyondFinra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {R K : Type} [CommRing R] [Field K] (φ : R →+* K)
    (hφ : Function.Injective φ) (n : ℕ) (W : Submodule K (Fin n → K))
    (g : (Matrix (Fin n) (Fin n) R)ˣ)
    (hg : ∀ j : Fin n, (j : ℕ) < Module.finrank K W →
      (fun a => φ ((g : Matrix (Fin n) (Fin n) R) a j)) ∈ W)
    (y : Fin n → R) (hy : (fun a => φ (y a)) ∈ W)
    (a : Fin n) (ha : Module.finrank K W ≤ (a : ℕ)) :
    (((g⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R).mulVec y) a = 0 := by
  classical
  have hr : Module.finrank K W ≤ n := by
    have := Submodule.finrank_le W
    simpa using this
  set r := Module.finrank K W with hrdef
  let G : Matrix (Fin n) (Fin n) K := (g : Matrix (Fin n) (Fin n) R).map φ
  let H : Matrix (Fin n) (Fin n) K := ((g⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R).map φ
  have hHG : H * G = 1 := by
    calc H * G = (RingHom.mapMatrix φ) (((g⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R) * (g : Matrix (Fin n) (Fin n) R)) :=
          ((RingHom.mapMatrix φ).map_mul _ _).symm
      _ = 1 := by rw [Units.inv_mul, map_one]
  let e : Fin r → (Fin n → K) := fun i => Pi.single (Fin.castLE hr i) 1
  let v : Fin r → (Fin n → K) := fun i => fun b => G b (Fin.castLE hr i)
  have hHv : ∀ i, H.mulVec (v i) = e i := by
    intro i
    have : v i = G.mulVec (Pi.single (Fin.castLE hr i) 1) := by
      ext b; simp [v, Matrix.mulVec_single]
    rw [this, Matrix.mulVec_mulVec, hHG, Matrix.one_mulVec]
  have hcomp : (Matrix.toLin' H) ∘ v = e := by
    funext i; simp only [Function.comp_apply, Matrix.toLin'_apply, hHv]
  have hli : LinearIndependent K v := by
    apply LinearIndependent.of_comp (Matrix.toLin' H)
    rw [hcomp]
    exact (Pi.linearIndependent_single_one (Fin n) K).comp _ (Fin.castLE_injective hr)
  have hle : Submodule.span K (Set.range v) ≤ W := by
    rw [Submodule.span_le, Set.range_subset_iff]
    intro i
    exact hg (Fin.castLE hr i) (by simp)
  have heq : Submodule.span K (Set.range v) = W := by
    apply Submodule.eq_of_le_of_finrank_eq hle
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hy' : (fun b => φ (y b)) ∈ Submodule.span K (Set.range v) := heq ▸ hy
  have hmap : H.mulVec (fun b => φ (y b)) ∈ Submodule.span K (Set.range e) := by
    have := Submodule.mem_map_of_mem (f := Matrix.toLin' H) hy'
    rw [Submodule.map_span, ← Set.range_comp, hcomp, Matrix.toLin'_apply] at this
    exact this
  have hker : Submodule.span K (Set.range e) ≤ LinearMap.ker (LinearMap.proj a) := by
    rw [Submodule.span_le, Set.range_subset_iff]
    intro i
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.proj_apply, e]
    apply Pi.single_eq_of_ne
    intro h
    have : ((Fin.castLE hr i : Fin n) : ℕ) = a := by rw [h]
    simp at this
    omega
  have h0 : (H.mulVec (fun b => φ (y b))) a = 0 := hker hmap
  have hcoe : φ ((((g⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R).mulVec y) a) =
      (H.mulVec (fun b => φ (y b))) a := by
    rw [RingHom.map_mulVec]
    rfl
  rw [h0] at hcoe
  exact (injective_iff_map_eq_zero φ).mp hφ _ hcoe
end GlobalTheory
