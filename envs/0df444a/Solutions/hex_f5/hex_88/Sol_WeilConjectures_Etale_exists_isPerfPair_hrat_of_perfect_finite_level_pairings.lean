-- Prove2me | solution 1 for WeilConjectures.Etale.exists_isPerfPair_hrat_of_perfect_finite_level_pairings
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-26T06:14:34.149728+00:00
-- url     : https://prove2.me/submissions/cf611a72-bb68-46eb-b0a6-b77f9b3d2314

import Mathlib
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_d3.hex_1d.Def_WeilConjectures_PoincareDuality_CurveTracePairing
import Definitions.hex_82.hex_8d.Def_WeilConjectures_PoincareDuality_PadicPairing
import Definitions.hex_14.hex_04.Def_WeilConjectures_TraceFormula_LevelSystem
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Definitions.hex_d7.hex_38.Def_WeilConjectures_TraceFormula_PerfectModel
import Theorems.hex_f0.hex_01.Thm_WeilConjectures_TraceFormula_MatCx_Hendo_pow
import Theorems.hex_10.hex_31.Thm_WeilConjectures_TraceFormula_MatCx_sum_neg_one_pow_mul_trace_eq_sum_neg_one_pow_mul_trace_Hendo
import Theorems.hex_20.hex_33.Thm_WeilConjectures_PoincareDuality_Padic_pairRat_flip_injective
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_isPerfPair_hrat_of_perfect_finite_level_pairings`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

namespace WeilConjectures.TraceFormula

open Matrix

universe u v

namespace MatCx

variable {R : Type u} [CommRing R] {r : ℕ → ℕ} (C : MatCx R r)

variable {C}

lemma Hendo_cls {φ : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} (hφ : C.IsEndo φ) {i : ℕ}
    (z : C.cyc i) : Hendo hφ i (C.cls z) = C.cls (cycEndo hφ i z) := rfl

variable {S : Type v} [CommRing S] (f : R →+* S)

variable {f} {C' : MatCx S r}

lemma Hmap_Hendo (hd : ∀ i, (C.d i).map f = C'.d i) {φ : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R}
    {φ' : ∀ i, Matrix (Fin (r i)) (Fin (r i)) S} (hφ : C.IsEndo φ) (hφ' : C'.IsEndo φ')
    (hm : ∀ i, (φ i).map f = φ' i) (i : ℕ) (x : C.H i) :
    Hmap hd i (Hendo hφ i x) = Hendo hφ' i (Hmap hd i x) := by
  obtain ⟨z, rfl⟩ := C.cls_surjective i x
  rw [Hendo_cls, Hmap_cls, Hmap_cls, Hendo_cls]
  congr 1
  refine Subtype.ext ?_
  change vmap f _ (φ i *ᵥ (z : Fin (r i) → R)) = φ' i *ᵥ vmap f _ (z : Fin (r i) → R)
  rw [vmap_mulVec, hm]

lemma subsingleton_H {i : ℕ} (h : r i = 0) : Subsingleton (C.H i) := by
  have : Subsingleton (Fin (r i) → R) := by rw [h]; infer_instance
  have : Subsingleton (C.cyc i) := inferInstance
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨x, rfl⟩ := C.cls_surjective i a
  obtain ⟨y, rfl⟩ := C.cls_surjective i b
  rw [Subsingleton.elim x y]

section Field

variable {K : Type u} [Field K] {C : MatCx K r} {φ : ∀ i, Matrix (Fin (r i)) (Fin (r i)) K}

lemma trace_eq_of_conj {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (e : A ≃ₗ[K] B) {f : A →ₗ[K] A} {g : B →ₗ[K] B} (h : e.toLinearMap ∘ₗ f = g ∘ₗ e.toLinearMap) :
    LinearMap.trace K A f = LinearMap.trace K B g := by
  have hg : e.conj f = g := by
    ext x
    have hx := LinearMap.congr_fun h (e.symm x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hx
    rw [LinearEquiv.conj_apply]
    exact hx
  rw [← hg, LinearMap.trace_conj']

end Field

end MatCx

end WeilConjectures.TraceFormula
end

end

section

noncomputable section

open CategoryTheory Matrix

namespace WeilConjectures.TraceFormula

open WeilConjectures.Etale

variable {ℓ : ℕ} [Fact ℓ.Prime] {r : ℕ → ℕ}

namespace LevelSystem

variable (S : LevelSystem ℓ r)

lemma ratEquiv_tmul (i : ℕ) (q : ℚ_[ℓ]) (x : S.Cz.H i) :
    S.ratEquiv i (q ⊗ₜ x) = q • S.gQ i x :=
  IsBaseChange.equiv_tmul _ q x

lemma gQ_Hendo (i : ℕ) (x : S.Cz.H i) :
    S.gQ i (MatCx.Hendo S.Φ_endo i x) = MatCx.Hendo S.Φq_endo i (S.gQ i x) :=
  MatCx.Hmap_Hendo (C' := S.Cq) (fun _ ↦ rfl) S.Φ_endo S.Φq_endo (fun _ ↦ rfl) i x

lemma ratEquiv_Hendo (i : ℕ) :
    (S.ratEquiv i).toLinearMap ∘ₗ (MatCx.Hendo S.Φ_endo i).baseChange ℚ_[ℓ] =
      MatCx.Hendo S.Φq_endo i ∘ₗ (S.ratEquiv i).toLinearMap := by
  refine TensorProduct.AlgebraTensorModule.ext fun q x ↦ ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearMap.baseChange_tmul, ratEquiv_tmul, map_smul, gQ_Hendo]

theorem toZModPow_altTraceZ (N m ν : ℕ) :
    PadicInt.toZModPow (p := ℓ) (ν + 1) (S.altTraceZ N m) =
      ∑ i ∈ Finset.range (N + 1), (-1) ^ i * Matrix.trace (S.φ ν i ^ m) := by
  rw [altTraceZ, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow, map_neg, map_one, AddMonoidHom.map_trace, Matrix.map_pow, Φ_map]

theorem altTrace_rat (N : ℕ) (hN : ∀ i, N < i → r i = 0) (m : ℕ) :
    ∑ i ∈ Finset.range (N + 1),
      (-1 : ℚ_[ℓ]) ^ i * LinearMap.trace ℚ_[ℓ] (S.Cq.H i) (MatCx.Hendo S.Φq_endo i ^ m) =
      algebraMap ℤ_[ℓ] ℚ_[ℓ] (S.altTraceZ N m) := by
  have h := WeilConjectures.TraceFormula.MatCx.sum_neg_one_pow_mul_trace_eq_sum_neg_one_pow_mul_trace_Hendo (S.Φq_endo.pow m) N hN
  rw [Finset.sum_congr rfl fun i _ ↦ by rw [← MatCx.Hendo_pow S.Φq_endo i m], ← h, altTraceZ,
    map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow, map_neg, map_one, AddMonoidHom.map_trace, Matrix.map_pow]

end LevelSystem

end WeilConjectures.TraceFormula
end

end

section

noncomputable section

open CategoryTheory AlgebraicGeometry Matrix

namespace WeilConjectures.TraceFormula

open WeilConjectures.Etale

universe u

variable {ℓ : ℕ} [Fact ℓ.Prime]

namespace PerfectModel

variable {X : Scheme.{u}} {g : X ⟶ X} {N : ℕ} (M : PerfectModel ℓ X g N)

lemma toLim_hintEquiv (i ν : ℕ) (x : Hint ℓ X i) :
    M.S.toLevel ν i (M.hintEquiv i x) = M.e ν i (x.1 ν) := by
  rw [← LevelSystem.toLim_apply]
  change (M.S.toLim i (M.hintAddEquiv i x)).1 ν = _
  rw [toLim_hintAddEquiv, hintLimEquiv_apply]

lemma hintEquiv_pullbackInt (i : ℕ) (x : Hint ℓ X i) :
    M.hintEquiv i (pullbackInt ℓ g i x) = MatCx.Hendo M.S.Φ_endo i (M.hintEquiv i x) := by
  apply M.S.toLim_injective i
  refine Subtype.ext (funext fun ν ↦ ?_)
  rw [LevelSystem.toLim_apply, LevelSystem.toLim_apply, toLim_hintEquiv]
  change M.e ν i (pullbackFin ℓ g ν i (x.1 ν)) = _
  rw [M.e_frob, LevelSystem.toLevel,
    MatCx.Hmap_Hendo (M.S.Cz_map ν) M.S.Φ_endo (M.S.φ_endo ν) (M.S.Φ_map ν) i,
    ← LevelSystem.toLevel, toLim_hintEquiv]

lemma hratEquiv_pullbackRat (i : ℕ) :
    (M.hratEquiv i).toLinearMap ∘ₗ pullbackRat ℓ g i =
      MatCx.Hendo M.S.Φq_endo i ∘ₗ (M.hratEquiv i).toLinearMap := by
  have h := M.S.ratEquiv_Hendo i
  refine TensorProduct.AlgebraTensorModule.ext fun q x ↦ ?_
  have hx := LinearMap.congr_fun h (q ⊗ₜ M.hintEquiv i x)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearMap.baseChange_tmul] at hx
  simp only [hratEquiv, pullbackRat, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearMap.baseChange_tmul, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    hintEquiv_pullbackInt]
  exact hx

lemma linearConj_pow {A B : Type*} [AddCommGroup A] [Module ℚ_[ℓ] A] [AddCommGroup B] [Module ℚ_[ℓ] B]
    (e : A ≃ₗ[ℚ_[ℓ]] B) {f : Module.End ℚ_[ℓ] A} {f' : Module.End ℚ_[ℓ] B}
    (h : e.toLinearMap ∘ₗ f = f' ∘ₗ e.toLinearMap) (m : ℕ) :
    e.toLinearMap ∘ₗ (f ^ m) = (f' ^ m) ∘ₗ e.toLinearMap := by
  induction m with
  | zero => ext; simp
  | succ m ih =>
    rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
      ih, LinearMap.comp_assoc, h, LinearMap.comp_assoc]

lemma trace_pullbackRat_pow (i m : ℕ) :
    LinearMap.trace ℚ_[ℓ] (Hrat ℓ X i) (pullbackRat ℓ g i ^ m) =
      LinearMap.trace ℚ_[ℓ] (M.S.Cq.H i) (MatCx.Hendo M.S.Φq_endo i ^ m) :=
  MatCx.trace_eq_of_conj (M.hratEquiv i) (linearConj_pow (M.hratEquiv i) (M.hratEquiv_pullbackRat i) m)

end PerfectModel

theorem perfect_padic_limit {X : Scheme.{u}} {g : X ⟶ X} {N : ℕ} (M : PerfectModel ℓ X g N) :
    (∀ ν i, (M.S.Cz.d i).map (PadicInt.toZModPow (ν + 1)) = (M.S.C ν).d i) ∧
    (∀ i, Nonempty (Hint ℓ X i ≃ₗ[ℤ_[ℓ]] M.S.Cz.H i)) ∧
    (∀ i, FiniteDimensional ℚ_[ℓ] (Hrat ℓ X i)) ∧
    (∀ i, N < i → Subsingleton (Hrat ℓ X i)) ∧
    ∀ m : ℕ,
      ∑ i ∈ Finset.range (N + 1),
        (-1 : ℚ_[ℓ]) ^ i * LinearMap.trace ℚ_[ℓ] (Hrat ℓ X i) (pullbackRat ℓ g i ^ m) =
          algebraMap ℤ_[ℓ] ℚ_[ℓ] (M.S.altTraceZ N m) ∧
      ∀ ν, PadicInt.toZModPow (ν + 1) (M.S.altTraceZ N m) =
        ∑ i ∈ Finset.range (N + 1), (-1) ^ i * Matrix.trace (M.S.φ ν i ^ m) := by
  refine ⟨M.S.Cz_map, fun i ↦ ⟨M.hintEquiv i⟩, fun i ↦ ?_, fun i hi ↦ ?_, fun m ↦ ⟨?_, ?_⟩⟩
  · exact LinearEquiv.finiteDimensional (M.hratEquiv i).symm
  · have := MatCx.subsingleton_H (C := M.S.Cq) (M.r_eq_zero i hi)
    exact (M.hratEquiv i).toEquiv.subsingleton
  · rw [← M.S.altTrace_rat N M.r_eq_zero m]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [M.trace_pullbackRat_pow]
  · exact M.S.toZModPow_altTraceZ N m

section Weil

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (ℓ : ℕ) [Fact ℓ.Prime]

end Weil

end WeilConjectures.TraceFormula
end

end

section

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale WeilConjectures.TraceFormula

variable (ℓ : ℕ) [Fact ℓ.Prime]

namespace Padic

variable {ℓ}

variable {X : Scheme.{0}} {g : X ⟶ X} {N : ℕ}

variable (pairQ : ∀ ν i, Hfin ℓ X ν i →+ Hfin ℓ X ν (N - i) →+ QlZl ℓ)

variable {pairQ} (hlev : HLev pairQ)

lemma pairRat_tmul {i : ℕ} (hi : i ≤ N) (a b : ℚ_[ℓ]) (x : Hint ℓ X i) (y : Hint ℓ X (N - i)) :
    pairRat hlev hi (a ⊗ₜ x) (b ⊗ₜ y) =
      a * (b * algebraMap ℤ_[ℓ] ℚ_[ℓ] (B hlev hi x y)) := by
  simp [pairRat, Blin, LinearMap.liftBaseChange_tmul, smul_eq_mul]

lemma B_frob {q : ℕ} (hfr : ∀ ν i, i ≤ N → ∀ x y,
      pairQ ν i (pullbackFin ℓ g ν i x) (pullbackFin ℓ g ν (N - i) y) = q • pairQ ν i x y)
    {i : ℕ} (hi : i ≤ N) (x : Hint ℓ X i) (y : Hint ℓ X (N - i)) :
    B hlev hi (pullbackInt ℓ g i x) (pullbackInt ℓ g (N - i) y) = q * B hlev hi x y :=
  B_eq hlev hi _ _ fun ν ↦ by
    rw [← nsmul_eq_mul, map_nsmul, phi_B]
    exact (hfr ν i hi _ _).symm

lemma pairRat_frob {q : ℕ} (hfr : ∀ ν i, i ≤ N → ∀ x y,
      pairQ ν i (pullbackFin ℓ g ν i x) (pullbackFin ℓ g ν (N - i) y) = q • pairQ ν i x y)
    {i : ℕ} (hi : i ≤ N) (x : Hrat ℓ X i) (y : Hrat ℓ X (N - i)) :
    pairRat hlev hi (pullbackRat ℓ g i x) (pullbackRat ℓ g (N - i) y) =
      (q : ℚ_[ℓ]) * pairRat hlev hi x y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b y =>
      simp only [pullbackRat, LinearMap.baseChange_tmul, pairRat_tmul, B_frob hlev hfr hi,
        map_mul, map_natCast]
      ring
    | add y y' hy hy' =>
      simp only [map_add]
      rw [hy, hy', mul_add]
  | add x x' hx hx' =>
    simp only [map_add, LinearMap.add_apply]
    rw [hx, hx', mul_add]

variable (hperf : ∀ ν i, i ≤ N → Function.Bijective (fun y ↦ (pairQ ν i).flip y))

include hlev hperf in
lemma finrank_le (M : PerfectModel ℓ X g N) {i : ℕ} (hi : i ≤ N) :
    Module.finrank ℚ_[ℓ] (Hrat ℓ X (N - i)) ≤ Module.finrank ℚ_[ℓ] (Hrat ℓ X i) := by
  have := (perfect_padic_limit M).2.2.1 i
  have := (perfect_padic_limit M).2.2.1 (N - i)
  have := LinearMap.finrank_le_finrank_of_injective (pairRat_flip_injective hlev hperf M hi)
  rwa [Subspace.dual_finrank_eq] at this

include hperf in

lemma pairRat_isPerfPair (M : PerfectModel ℓ X g N) {i : ℕ} (hi : i ≤ N) :
    (pairRat hlev hi).IsPerfPair := by
  have := (perfect_padic_limit M).2.2.1 i
  have := (perfect_padic_limit M).2.2.1 (N - i)
  have hinj := pairRat_flip_injective hlev hperf M hi
  have h1 := finrank_le hlev hperf M hi
  have h2 := finrank_le hlev hperf M (Nat.sub_le N i)
  rw [Nat.sub_sub_self hi] at h2
  have hsurj : Function.Surjective (pairRat hlev hi) :=
    (LinearMap.flip_injective_iff₁ (B := pairRat hlev hi)).mp hinj
  have hinjp : Function.Injective (pairRat hlev hi) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Subspace.dual_finrank_eq]; omega)).mpr hsurj
  exact LinearMap.IsPerfPair.of_injective hinjp hinj

end Padic

open WeilConjectures.PoincareDuality.Padic in

/-- Perfect pairings on $H^*(X,\mathbb Z/\ell^{\nu+1})$ with values in $\mathbb Q_\ell/\mathbb Z_\ell$ give perfect pairings $H^i(X,\mathbb Q_\ell)\times H^{N-i}(X,\mathbb Q_\ell)\to\mathbb Q_\ell$ -/
theorem _root_.solution {X : Scheme.{0}} (g : X ⟶ X) (N : ℕ) (M : PerfectModel ℓ X g N) (q : ℕ)
    (pairQ : ∀ ν i, Hfin ℓ X ν i →+ Hfin ℓ X ν (N - i) →+ QlZl ℓ)
    (hperf : ∀ ν i, i ≤ N → Function.Bijective (fun y ↦ (pairQ ν i).flip y))
    (hlev : ∀ ν i, i ≤ N → ∀ x y,
      pairQ ν i (redH ℓ X ν i x) (redH ℓ X ν (N - i) y) = ℓ • pairQ (ν + 1) i x y)
    (hfr : ∀ ν i, i ≤ N → ∀ x y,
      pairQ ν i (pullbackFin ℓ g ν i x) (pullbackFin ℓ g ν (N - i) y) = q • pairQ ν i x y) :
    ∃ pair : ∀ i, Hrat ℓ X i →ₗ[ℚ_[ℓ]] Hrat ℓ X (N - i) →ₗ[ℚ_[ℓ]] ℚ_[ℓ],
      (∀ i ≤ N, (pair i).IsPerfPair) ∧
      ∀ i ≤ N, ∀ x y, pair i (pullbackRat ℓ g i x) (pullbackRat ℓ g (N - i) y) =
        (q : ℚ_[ℓ]) * pair i x y := by
  have hlev' : HLev pairQ := hlev
  refine ⟨fun i ↦ if hi : i ≤ N then pairRat hlev' hi else 0, fun i hi ↦ ?_, fun i hi x y ↦ ?_⟩
  · simp only [dif_pos hi]
    exact pairRat_isPerfPair hlev' hperf M hi
  · simp only [dif_pos hi]
    exact pairRat_frob hlev' hfr hi x y

end WeilConjectures.PoincareDuality
end

end
