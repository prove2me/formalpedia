-- Prove2me | solution 1 for FullHolant.Supplement.projective_maximality
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-18T06:28:49.83117+00:00
-- url     : https://prove2.me/submissions/8c042263-fd31-4045-856b-ce6f09b1e371

import Mathlib
import Theorems.hex_19.hex_20.Thm_FullHolant_Supplement_lemma_F_6_11_bounded_projective_orders
set_option autoImplicit false

open FullHolant.Supplement
noncomputable section
namespace HolantProjective
abbrev Mat := Matrix Bool Bool ℂ
abbrev Poly := MvPolynomial (Bool × Bool) ℂ

def coeff {R : Type} [CommRing R] (t d : R) : ℕ → R × R
  | 0 => (0,1)
  | n+1 => (t * (coeff t d n).1 + (coeff t d n).2, -d * (coeff t d n).1)

def tr (T : Mat) := T false false + T true true
def dt (T : Mat) := T false false * T true true - T false true * T true false

lemma ch (T : Mat) : T * T = tr T • T - dt T • (1 : Mat) := by
  ext i j
  cases i <;> cases j <;> simp [tr, dt, Matrix.mul_apply] <;> ring

lemma expansion (T : Mat) (n : ℕ) :
    T^n = (coeff (tr T) (dt T) n).1 • T + (coeff (tr T) (dt T) n).2 • (1 : Mat) := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    rw [pow_succ, ih, add_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul, ch,
      smul_sub, smul_smul, smul_smul, coeff, add_smul, neg_mul, neg_smul]
    simp only [mul_comm (tr T), mul_comm (dt T)]
    abel

lemma atId (n : ℕ) : coeff (tr 1) (dt 1) n = ((n : ℂ), 1 - (n : ℂ)) := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    rw [coeff, ih]
    simp [tr, dt]
    ring

def scalar (T : Mat) := ∃ c : ℂ, T = c • (1 : Mat)

lemma vanish {T : Mat} {n : ℕ} (h : scalar (T^n)) (ht : ¬ scalar T) :
    (coeff (tr T) (dt T) n).1 = 0 := by
  obtain ⟨c,hc⟩ := h
  rw [expansion] at hc
  let a := (coeff (tr T) (dt T) n).1
  let b := (coeff (tr T) (dt T) n).2
  by_contra ha
  apply ht
  refine ⟨a⁻¹ * (c-b), ?_⟩
  rw [mul_smul, sub_smul, sub_eq_of_eq_add hc.symm]
  exact (inv_smul_smul₀ ha T).symm

open MvPolynomial in
def sep (n : ℕ) (B : Mat) : Poly :=
  let u := fun i j => X (i,false) * C (B false j) + X (i,true) * C (B true j)
  (coeff (u false false + u true true)
    (u false false * u true true - u false true * u true false) n).1

def ev (T : Mat) : Poly →+* ℂ := MvPolynomial.eval (fun p => T p.1 p.2)

lemma evalC (T : Mat) (a b : Poly) (n : ℕ) :
    Prod.map (ev T) (ev T) (coeff a b n) = coeff (ev T a) (ev T b) n := by
  induction n with
  | zero => simp [coeff]
  | succ n ih => rw [coeff, coeff, ← ih]; simp

lemma evalSep (T B : Mat) (n : ℕ) :
    ev T (sep n B) = (coeff (tr (T*B)) (dt (T*B)) n).1 := by
  unfold sep
  dsimp only
  have h (a b : Poly) : ev T (coeff a b n).1 = (coeff (ev T a) (ev T b) n).1 :=
    congrArg Prod.fst (evalC T a b n)
  rw [h]
  simp [ev, tr, dt, Matrix.mul_apply, add_comm]

def good (L : IntermediateField ℚ ℂ) (T : Mat) : Prop :=
  IsUnit T.det ∧ (∃ c : ℂ, c ≠ 0 ∧ ∀ i j, c * T i j ∈ L) ∧
  ∃ n : ℕ, 0 < n ∧ scalar (T ^ n)

lemma uniform (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L] :
    ∃ N : ℕ, 0 < N ∧ ∀ T, good L T → scalar (T^N) := by
  classical
  obtain ⟨m, hm⟩ := (lemma_F_6_11_bounded_projective_orders L).2
  refine ⟨m.factorial, Nat.factorial_pos _, ?_⟩
  rintro T ⟨ht, ⟨c,hc,hl⟩, hex⟩
  let e : Bool ≃ Fin 2 := Fintype.equivFinOfCardEq (by decide)
  let E := Matrix.reindexAlgEquiv ℂ ℂ e
  let U := E (c • T)
  have hu (n : ℕ) : (∃ a : ℂ, U ^ n = a • 1) ↔ scalar (T^n) := by
    dsimp only [U]
    rw [← map_pow,smul_pow]
    constructor
    · rintro ⟨a,ha⟩
      refine ⟨(c^n)⁻¹ * a, ?_⟩
      have hh : c^n • T^n = a • (1 : Mat) := E.injective (by rw [ha, map_smul, map_one])
      rw [mul_smul, ← hh,inv_smul_smul₀ (pow_ne_zero n hc)]
    · rintro ⟨a,ha⟩
      exact ⟨c^n * a, by rw [ha,smul_smul,map_smul,map_one]⟩
  have hd : U.det ≠ 0 := by
    dsimp only [U,E]
    rw [Matrix.coe_reindexAlgEquiv,Matrix.det_reindex_self,Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hc) ht.ne_zero
  obtain ⟨hn,hs⟩ := Nat.find_spec hex
  have hle := hm U (Nat.find hex) (fun i j => hl (e.symm i) (e.symm j)) hd hn
    ((hu _).mpr hs) (fun k hk hlt he => Nat.find_min hex hlt ⟨hk, (hu k).mp he⟩)
  obtain ⟨k,hk⟩ := Nat.dvd_factorial hn hle
  obtain ⟨a,ha⟩ := hs
  exact ⟨a^k, by rw [hk,pow_mul,ha,smul_pow,one_pow]⟩

lemma inverse_mem {S : Set Mat}
    (hs : ∀ T ∈ S, ∀ c : ℂ, c ≠ 0 → c • T ∈ S)
    (hm : ∀ T ∈ S, ∀ U ∈ S, T * U ∈ S)
    {L : IntermediateField ℚ ℂ} {T : Mat} (hg : good L T) (ht : T ∈ S) :
    T⁻¹ ∈ S := by
  obtain ⟨hu,_,n,hn,c,hc⟩ := hg
  have hpow (k : ℕ) (hk : 0 < k) : T^k ∈ S := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hz : k = 0
      · simpa [hz] using ht
      rw [pow_succ]
      exact hm _ (ih (by omega)) _ ht
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact (IsUnit.pow n ((Matrix.isUnit_iff_isUnit_det _).mpr hu)).ne_zero hc
  have h : T ^ (n+n-1) = (c*c) • T⁻¹ := by
    calc
      _ = T ^ (n+n-1) * (T * T⁻¹) := by rw [Matrix.mul_nonsing_inv T hu,mul_one]
      _ = _ := by
        rw [← mul_assoc, ← pow_succ, show n+n-1+1=n+n by omega, pow_add, hc,
          Matrix.smul_mul, one_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul, smul_smul]
  have hi := hs _ (hpow (n+n-1) (by omega)) (c*c)⁻¹ (inv_ne_zero (mul_ne_zero hc0 hc0))
  rwa [h,inv_smul_smul₀ (mul_ne_zero hc0 hc0)] at hi

def mark (N : ℕ) (S : Set Mat) : Ideal Poly :=
  Ideal.span ((fun T : Mat => sep N T⁻¹) '' S)

lemma growth {L : IntermediateField ℚ ℂ} {N : ℕ}
    (hn : 0 < N) (he : ∀ T, good L T → scalar (T^N))
    {S R : Set Mat}
    (hs : ∀ T ∈ S, ∀ c : ℂ, c ≠ 0 → c • T ∈ S)
    (hr : ∀ T ∈ R, ∀ c : ℂ, c ≠ 0 → c • T ∈ R)
    (hm : ∀ T ∈ R, ∀ U ∈ R, T * U ∈ R)
    (hg : ∀ T ∈ R, good L T) (hlt : S ⊂ R) : mark N S < mark N R := by
  obtain ⟨Y,hy,hys⟩ := Set.exists_of_ssubset hlt
  have hk : mark N S ≤ RingHom.ker (ev Y) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨T,ht,rfl⟩
    apply RingHom.mem_ker.mpr
    rw [evalSep]
    have ht' := hlt.1 ht
    have hm' := hm Y hy _ (inverse_mem hr hm (hg T ht') ht')
    apply vanish (he _ (hg _ hm'))
    rintro ⟨c,hc⟩
    have heq : Y = c • T := by
      calc
        _ = Y * T⁻¹ * T := by rw [mul_assoc,Matrix.nonsing_inv_mul _ (hg T ht').1,mul_one]
        _ = _ := by rw [hc, Matrix.smul_mul, one_mul]
    have hne : c ≠ 0 := by
      rintro rfl
      rw [zero_smul] at heq
      exact ((Matrix.isUnit_iff_isUnit_det _).mpr (hg Y hy).1).ne_zero heq
    exact hys (heq.symm ▸ hs _ ht c hne)
  refine lt_of_le_not_ge (Ideal.span_mono (Set.image_mono hlt.1)) ?_
  intro hle
  have hy' : sep N Y⁻¹ ∈ mark N R := Ideal.subset_span ⟨Y,hy,rfl⟩
  have hzero := RingHom.mem_ker.mp (hk (hle hy'))
  rw [evalSep, Matrix.mul_nonsing_inv _ (hg Y hy).1, atId] at hzero
  exact (Nat.cast_ne_zero.mpr hn.ne' : (N : ℂ) ≠ 0) hzero

end HolantProjective
end
open HolantProjective
open FullHolant.Supplement
theorem solution (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L]
    (C : Set (Set (Matrix Bool Bool ℂ))) (hne : C.Nonempty)
    (hs : ∀ S ∈ C, ∀ T ∈ S, ∀ c : ℂ, c ≠ 0 → c • T ∈ S)
    (hm : ∀ S ∈ C, ∀ T ∈ S, ∀ U ∈ S, T * U ∈ S)
    (hu : ∀ S ∈ C, ∀ T ∈ S, IsUnit T.det)
    (hl : ∀ S ∈ C, ∀ T ∈ S, ∃ c : ℂ, c ≠ 0 ∧ ∀ i j, c * T i j ∈ L)
    (ho : ∀ S ∈ C, ∀ T ∈ S, ∃ n : ℕ, 0 < n ∧ ∃ c : ℂ, T^n = c • 1) :
    ∃ S ∈ C, ∀ R ∈ C, ¬ S ⊂ R := by
  obtain ⟨N,hn,he⟩ := uniform L
  have hw : WellFounded ((· > ·) : Ideal Poly → Ideal Poly → Prop) :=
    IsNoetherian.wf (by infer_instance : IsNoetherian Poly Poly)
  obtain ⟨_,⟨S,hS,rfl⟩,hmax⟩ := hw.has_min (mark N '' C) (hne.image _)
  refine ⟨S,hS,fun R hR hlt => hmax _ ⟨R,hR,rfl⟩ ?_⟩
  exact growth hn he (hs S hS) (hs R hR) (hm R hR)
    (fun T ht => ⟨hu R hR T ht,hl R hR T ht,ho R hR T ht⟩) hlt


