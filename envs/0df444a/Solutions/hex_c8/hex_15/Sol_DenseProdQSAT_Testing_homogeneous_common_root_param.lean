-- Prove2me | solution 1 for DenseProdQSAT.Testing.homogeneous_common_root_param
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:04:12.192883+00:00
-- url     : https://prove2.me/submissions/475b32c7-2fb0-45ae-bd36-33a3a5384adf

import Mathlib
set_option autoImplicit false


open Polynomial

namespace ELim

lemma res_eq_zero_of_common_root {f g : ℂ[X]} {N : ℕ} (hf : f.natDegree ≤ N)
    (hg : g.natDegree ≤ N) (hN : N ≠ 0) (y : ℂ) (hfy : f.eval y = 0)
    (hgy : g.eval y = 0) : resultant f g N N = 0 := by
  obtain ⟨p, q, -, -, h⟩ := exists_mul_add_mul_eq_C_resultant f g hf hg (Or.inl hN)
  have := congrArg (eval y) h
  rw [eval_add, eval_mul, eval_mul, hfy, hgy, eval_C] at this
  simpa using this.symm

lemma common_root_of_res {ι : Type*} [Fintype ι] (idx : ι → ℕ) (hidx : Function.Injective idx)
    (s : ℕ) (hs : ∀ j, idx j < s) (f : ι → ℂ[X]) (N : ℕ) (hf : ∀ j, (f j).natDegree ≤ N)
    (j1 : ι) (hj1 : (f j1).coeff N ≠ 0)
    (hres : ∀ t : ℕ, t ≤ N * s →
      resultant (f j1) (∑ j, (t ^ idx j) • f j) N N = 0) :
    ∃ y : ℂ, ∀ j, (f j).eval y = 0 := by
  classical
  by_contra hno
  push Not at hno
  set F := f j1 with hFdef
  have hFdeg : F.natDegree = N := le_antisymm (hf j1) (le_natDegree_of_ne_zero hj1)
  have hF0 : F ≠ 0 := by rintro h; rw [h] at hj1; simp at hj1
  let S := F.roots.toFinset
  let q : ℂ → ℂ[X] := fun ρ => ∑ j, C ((f j).eval ρ) * X ^ idx j
  have hq0 : ∀ ρ, q ρ ≠ 0 := by
    intro ρ hq
    obtain ⟨j, hj⟩ := hno ρ
    have := congrArg (fun r => r.coeff (idx j)) hq
    simp only [q, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
    rw [Finset.sum_eq_single j] at this
    · simp at this; exact hj this
    · intro b _ hb; rw [if_neg]; exact fun h => hb (hidx h.symm)
    · simp
  have hqdeg : ∀ ρ, (q ρ).roots.toFinset.card ≤ s := by
    intro ρ
    refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
    refine natDegree_sum_le_of_forall_le _ _ (fun j _ => ?_)
    exact (natDegree_C_mul_X_pow_le _ _).trans (hs j).le
  let bad := S.biUnion (fun ρ => (q ρ).roots.toFinset)
  have hbad : bad.card ≤ N * s := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ ρ ∈ S, (q ρ).roots.toFinset.card ≤ ∑ ρ ∈ S, s :=
          Finset.sum_le_sum (fun ρ _ => hqdeg ρ)
      _ = S.card * s := by simp
      _ ≤ N * s := by
        apply Nat.mul_le_mul_right
        exact (Multiset.toFinset_card_le _).trans (hFdeg ▸ card_roots' F)
  let T := (Finset.range (N * s + 1)).image (fun t : ℕ => (t : ℂ))
  have hT : T.card = N * s + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  obtain ⟨z, hzT, hzbad⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := bad) (t := T)
    (by omega)
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hzT
  have ht' : t ≤ N * s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  set g := ∑ j, (t ^ idx j) • f j with hg
  have hgρ : ∀ ρ ∈ S, g.eval ρ ≠ 0 := by
    intro ρ hρ
    have hnot : (t:ℂ) ∉ (q ρ).roots.toFinset :=
      fun h => hzbad (Finset.mem_biUnion.mpr ⟨ρ, hρ, h⟩)
    rw [Multiset.mem_toFinset, mem_roots (hq0 ρ), IsRoot.def] at hnot
    have e1 : g.eval ρ = (q ρ).eval (t:ℂ) := by
      simp only [g, q, eval_finsetSum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [eval_smul, eval_mul, eval_C, eval_pow, eval_X, nsmul_eq_mul]
      push_cast; ring
    rw [e1]; exact hnot
  have hcop : IsCoprime F g := by
    rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℂ) (K := ℂ)]
    intro a
    by_cases ha : F.eval a = 0
    · right
      have : a ∈ S := by rw [Multiset.mem_toFinset, mem_roots hF0]; exact ha
      simpa using hgρ a this
    · left; simpa using ha
  have hne := resultant_ne_zero F g hcop
  have hgdeg : g.natDegree ≤ N := by
    refine natDegree_sum_le_of_forall_le _ _ (fun j _ => ?_)
    exact (natDegree_smul_le _ _).trans (hf j)
  have key := resultant_add_right_deg (f := F) (g := g) (m := N) (n := g.natDegree)
    (N - g.natDegree) le_rfl
  rw [Nat.add_sub_cancel' hgdeg] at key
  have h0 := hres t ht'
  rw [key] at h0
  have hne' : resultant F g N g.natDegree ≠ 0 := hFdeg ▸ hne
  rcases mul_eq_zero.mp h0 with h | h
  · exact pow_ne_zero _ hj1 h
  · exact hne' h

end ELim

open Polynomial

namespace ELim

/-- coefficient-degree predicate -/
def CD {σ κ : Type*} (e : ℕ) (F : MvPolynomial σ (MvPolynomial κ ℂ)) : Prop :=
  ∀ m, (F.coeff m).totalDegree ≤ e

section CD
variable {σ κ : Type*}

lemma CD_zero (e : ℕ) : CD e (0 : MvPolynomial σ (MvPolynomial κ ℂ)) := by
  intro m; simp

lemma CD_mono {e e' : ℕ} (h : e ≤ e') {F : MvPolynomial σ (MvPolynomial κ ℂ)} (hF : CD e F) :
    CD e' F := fun m => (hF m).trans h

lemma CD_add {e : ℕ} {F G : MvPolynomial σ (MvPolynomial κ ℂ)} (hF : CD e F) (hG : CD e G) :
    CD e (F + G) := by
  intro m
  rw [MvPolynomial.coeff_add]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hF m) (hG m))

lemma CD_neg {e : ℕ} {F : MvPolynomial σ (MvPolynomial κ ℂ)} (hF : CD e F) : CD e (-F) := by
  intro m
  rw [MvPolynomial.coeff_neg, MvPolynomial.totalDegree_neg]
  exact hF m

lemma CD_nsmul {e : ℕ} {F : MvPolynomial σ (MvPolynomial κ ℂ)} (hF : CD e F) (n : ℕ) :
    CD e (n • F) := by
  intro m
  rw [MvPolynomial.coeff_smul]
  exact (MvPolynomial.totalDegree_smul_le _ _).trans (hF m)

lemma CD_sum {ι : Type*} (s : Finset ι) {e : ℕ} (F : ι → MvPolynomial σ (MvPolynomial κ ℂ))
    (hF : ∀ i ∈ s, CD e (F i)) : CD e (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CD_zero e
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact CD_add (hF a (by simp)) (ih (fun i hi => hF i (by simp [hi])))

lemma CD_mul {e₁ e₂ : ℕ} {F G : MvPolynomial σ (MvPolynomial κ ℂ)} (hF : CD e₁ F)
    (hG : CD e₂ G) : CD (e₁ + e₂) (F * G) := by
  classical
  intro m
  rw [MvPolynomial.coeff_mul]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (hF _) (hG _))

lemma CD_one : CD 0 (1 : MvPolynomial σ (MvPolynomial κ ℂ)) := by
  classical
  intro m
  rw [MvPolynomial.coeff_one]
  split_ifs <;> simp

lemma CD_prod {ι : Type*} (s : Finset ι) (e : ι → ℕ) (F : ι → MvPolynomial σ (MvPolynomial κ ℂ))
    (hF : ∀ i ∈ s, CD (e i) (F i)) : CD (∑ i ∈ s, e i) (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CD_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact CD_mul (hF a (by simp)) (ih (fun i hi => hF i (by simp [hi])))

lemma CD_units_smul {e : ℕ} {F : MvPolynomial σ (MvPolynomial κ ℂ)} (hF : CD e F) (u : ℤˣ) :
    CD e (u • F) := by
  rcases Int.units_eq_one_or u with h | h <;> subst h
  · simpa using hF
  · simpa using CD_neg hF

lemma CD_resultant (f g : (MvPolynomial σ (MvPolynomial κ ℂ))[X]) (N e : ℕ)
    (hf : ∀ k, CD e (f.coeff k)) (hg : ∀ k, CD e (g.coeff k)) :
    CD ((N + N) * e) (resultant f g N N) := by
  classical
  have hent : ∀ i j, CD e (sylvester f g N N i j) := by
    intro i j
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      · exact hg _
      · exact CD_zero e
    | right j₁ =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      · exact hf _
      · exact CD_zero e
  rw [resultant, Matrix.det_apply]
  refine CD_sum _ _ (fun τ _ => CD_units_smul ?_ _)
  have := CD_prod Finset.univ (fun _ => e) _ (fun i _ => hent (τ i) i)
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using this

end CD

section Hom
variable {σ R : Type*} [CommRing R]

lemma resultant_isHomogeneous (f g : (MvPolynomial σ R)[X]) (N : ℕ)
    (hf : ∀ k ≤ N, (f.coeff k).IsHomogeneous (N - k))
    (hg : ∀ k ≤ N, (g.coeff k).IsHomogeneous (N - k)) :
    (resultant f g N N).IsHomogeneous (N * N) := by
  classical
  let c : Fin (N + N) → ℕ := fun j =>
    Fin.addCases (fun j₁ : Fin N => (j₁ : ℕ)) (fun j₁ : Fin N => (j₁ : ℕ)) j
  have hent : ∀ i j, (sylvester f g N N i j).IsHomogeneous (N + c j - i) ∧
      (sylvester f g N N i j ≠ 0 → (i : ℕ) ≤ N + c j) := by
    intro i j
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left, c, Set.mem_Icc]
      split_ifs with h
      · refine ⟨?_, fun _ => by omega⟩
        have := hg (i - j₁) (by omega)
        convert this using 1; omega
      · exact ⟨MvPolynomial.isHomogeneous_zero _ _ _, fun h' => absurd rfl h'⟩
    | right j₁ =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_right, c, Set.mem_Icc]
      split_ifs with h
      · refine ⟨?_, fun _ => by omega⟩
        have := hf (i - j₁) (by omega)
        convert this using 1; omega
      · exact ⟨MvPolynomial.isHomogeneous_zero _ _ _, fun h' => absurd rfl h'⟩
  have hcsum : ∑ i : Fin (N + N), (N + c i) = 2 * (N * N + ∑ i ∈ Finset.range N, i) := by
    rw [Fin.sum_univ_add]
    simp only [c, Fin.addCases_left, Fin.addCases_right]
    rw [Fin.sum_univ_eq_sum_range (fun i => N + i) N, Finset.sum_add_distrib]
    simp; ring
  rw [resultant, Matrix.det_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ (fun τ _ => ?_)
  have hprod : (∏ i, sylvester f g N N (τ i) i).IsHomogeneous (N * N) := by
    by_cases h0 : ∏ i, sylvester f g N N (τ i) i = 0
    · rw [h0]; exact MvPolynomial.isHomogeneous_zero _ _ _
    have hall : ∀ i, sylvester f g N N (τ i) i ≠ 0 := fun i hi =>
      h0 (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    have hband : ∀ i, ((τ i : Fin (N + N)) : ℕ) ≤ N + c i := fun i => (hent (τ i) i).2 (hall i)
    have := MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun i => N + c i - τ i)
      (fun i _ => (hent (τ i) i).1)
    convert this using 1
    have h1 : ∑ i, (N + c i - (τ i : ℕ)) + ∑ i, ((τ i : Fin (N + N)) : ℕ) = ∑ i, (N + c i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (hband i))
    have h2 : ∑ i, ((τ i : Fin (N + N)) : ℕ) = ∑ i ∈ Finset.range (N + N), i := by
      rw [Equiv.sum_comp τ (fun i : Fin (N + N) => (i : ℕ))]
      exact Fin.sum_univ_eq_sum_range (fun i => i) _
    have ha := Finset.sum_range_id_mul_two N
    have hb := Finset.sum_range_id_mul_two (N + N)
    rw [h2, hcsum] at h1
    rcases N with _ | n
    · simp
    · simp only [Nat.add_sub_cancel] at ha hb
      rw [show n + 1 + (n + 1) - 1 = 2 * n + 1 by omega] at hb
      nlinarith
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> rw [h]
  · simpa using hprod
  · simpa using hprod.neg

end Hom

end ELim

open Polynomial

namespace ELim

def Dfun : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, N => 1 + Dfun d (N * N) * (N + N)

lemma Dfun_le_aux (d : ℕ) : ∀ N, Dfun d N ≤ (3 * (N + 1)) ^ (2 ^ (d + 1) - 1) := by
  induction d with
  | zero => intro N; simp [Dfun]
  | succ d ih =>
    intro N
    have h1 := ih (N * N)
    set K := 2 ^ (d + 1) - 1 with hK
    have hK2 : 2 ^ (d + 1 + 1) - 1 = 2 * K + 1 := by
      have := Nat.one_le_two_pow (n := d + 1)
      rw [pow_succ]; omega
    rw [hK2]
    have h2 : (3 * (N * N + 1)) ^ K ≤ (3 * (N + 1)) ^ (2 * K) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (by nlinarith) K
    have hW : 1 ≤ (3 * (N + 1)) ^ (2 * K) := Nat.one_le_pow _ _ (by omega)
    set W := (3 * (N + 1)) ^ (2 * K)
    show 1 + Dfun d (N * N) * (N + N) ≤ _
    rw [pow_succ]
    calc 1 + Dfun d (N * N) * (N + N) ≤ 1 + W * (N + N) := by gcongr; exact h1.trans h2
      _ ≤ W * (3 * (N + 1)) := by nlinarith

lemma Dfun_le (d N : ℕ) : Dfun d N ≤ (3 * (N + 1)) ^ (2 ^ (d + 1)) :=
  (Dfun_le_aux d N).trans (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))

variable {κ : Type}

lemma fse_map {d : ℕ} (φ : MvPolynomial κ ℂ →+* ℂ) (F : MvPolynomial (Fin (d + 1)) (MvPolynomial κ ℂ)) :
    MvPolynomial.finSuccEquiv ℂ d (MvPolynomial.map φ F) =
      Polynomial.map (MvPolynomial.map φ) (MvPolynomial.finSuccEquiv _ d F) := by
  ext k m
  simp [Polynomial.coeff_map, MvPolynomial.coeff_map, MvPolynomial.finSuccEquiv_coeff_coeff]

/-- evaluation at params then at v -/
noncomputable def psi {d : ℕ} (p : κ → ℂ) (v : Fin d → ℂ) :
    MvPolynomial (Fin d) (MvPolynomial κ ℂ) →+* ℂ :=
  (MvPolynomial.eval v).comp (MvPolynomial.map (MvPolynomial.eval p))

lemma eval_split {d : ℕ} (p : κ → ℂ) (x : Fin (d + 1) → ℂ)
    (F : MvPolynomial (Fin (d + 1)) (MvPolynomial κ ℂ)) :
    MvPolynomial.eval x (MvPolynomial.map (MvPolynomial.eval p) F) =
      ((MvPolynomial.finSuccEquiv _ d F).map (psi p (Fin.tail x))).eval (x 0) := by
  conv_lhs => rw [← Fin.cons_self_tail x]
  rw [MvPolynomial.eval_eq_eval_mv_eval', fse_map, Polynomial.map_map]
  rfl


lemma map_nsmul' {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S) (f : R[X]) (n : ℕ) :
    (n • f).map φ = n • f.map φ := by
  rw [nsmul_eq_mul, Polynomial.map_mul, Polynomial.map_natCast, nsmul_eq_mul]

theorem T (d : ℕ) : ∀ (κ ι : Type) [Fintype ι] (N e : ℕ)
    (G : ι → MvPolynomial (Fin d) (MvPolynomial κ ℂ)),
    (∀ i, (G i).IsHomogeneous N) → (∀ i, CD e (G i)) →
    ∃ (s : ℕ) (Q : Fin s → MvPolynomial κ ℂ), (∀ b, (Q b).totalDegree ≤ Dfun d N * e) ∧
      ∀ p : κ → ℂ, ((∃ v : Fin d → ℂ, v ≠ 0 ∧
          ∀ i, MvPolynomial.eval v (MvPolynomial.map (MvPolynomial.eval p) (G i)) = 0) ↔
        ∀ b, MvPolynomial.eval p (Q b) = 0) := by
  induction d with
  | zero =>
    intro κ ι _ N e G _ _
    refine ⟨1, fun _ => 1, fun _ => by simp, fun p => ?_⟩
    constructor
    · rintro ⟨v, hv, -⟩; exact absurd (Subsingleton.elim v 0) hv
    · intro h; exact absurd (h 0) (by simp)
  | succ d ih =>
    intro κ ι _ N e G hG hGe
    classical
    let P : ι → (MvPolynomial (Fin d) (MvPolynomial κ ℂ))[X] :=
      fun j => MvPolynomial.finSuccEquiv _ d (G j)
    have hPhom : ∀ j, ∀ k ≤ N, ((P j).coeff k).IsHomogeneous (N - k) := fun j k hk =>
      MvPolynomial.IsHomogeneous.finSuccEquiv_coeff_isHomogeneous (hG j) k (N - k) (by omega)
    have hPnat : ∀ j, (P j).natDegree ≤ N := by
      intro j
      simp only [P]
      rw [MvPolynomial.natDegree_finSuccEquiv]
      exact (MvPolynomial.degreeOf_le_totalDegree _ _).trans (hG j).totalDegree_le
    have hPCD : ∀ j k, CD e ((P j).coeff k) := by
      intro j k m
      simp only [P]
      rw [MvPolynomial.finSuccEquiv_coeff_coeff]
      exact hGe j _
    let c : ι → MvPolynomial κ ℂ := fun j => ((P j).coeff N).coeff 0
    have hcN : ∀ j, (P j).coeff N = MvPolynomial.C (c j) := by
      intro j
      have h0 : ((P j).coeff N).totalDegree = 0 :=
        Nat.le_zero.mp (by simpa using (hPhom j N le_rfl).totalDegree_le)
      exact MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
    have hc_deg : ∀ j, (c j).totalDegree ≤ e := fun j => hPCD j N 0
    let s := Fintype.card ι
    let eι := Fintype.equivFin ι
    let idx : ι → ℕ := fun j => (eι j : ℕ)
    have hidx : Function.Injective idx := fun a b h => eι.injective (Fin.ext h)
    have hidxs : ∀ j, idx j < s := fun j => (eι j).isLt
    let Gt : ℕ → (MvPolynomial (Fin d) (MvPolynomial κ ℂ))[X] := fun t => ∑ j, (t ^ idx j) • P j
    let R : ι × Fin (N * s + 1) → MvPolynomial (Fin d) (MvPolynomial κ ℂ) :=
      fun x => resultant (P x.1) (Gt x.2) N N
    have hGtcoeff : ∀ t k, (Gt t).coeff k = ∑ j, (t ^ idx j) • (P j).coeff k := by
      intro t k; simp only [Gt, Polynomial.finsetSum_coeff, Polynomial.coeff_smul]
    have hRhom : ∀ x, (R x).IsHomogeneous (N * N) := by
      intro x
      refine resultant_isHomogeneous _ _ N (hPhom x.1) (fun k hk => ?_)
      rw [hGtcoeff]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ (fun j _ => ?_)
      exact (MvPolynomial.mem_homogeneousSubmodule _ _).mp
        (nsmul_mem ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr (hPhom j k hk)) _)
    have hRCD : ∀ x, CD ((N + N) * e) (R x) := by
      intro x
      refine CD_resultant _ _ N e (hPCD x.1) (fun k => ?_)
      rw [hGtcoeff]
      exact CD_sum _ _ (fun j _ => CD_nsmul (hPCD j k) _)
    obtain ⟨s', Q', hQdeg, hQ⟩ := ih κ (ι × Fin (N * s + 1)) (N * N) ((N + N) * e) R hRhom hRCD
    let e2 := Fintype.equivFin (ι × Fin s')
    refine ⟨Fintype.card (ι × Fin s'), fun b => c (e2.symm b).1 * Q' (e2.symm b).2, ?_, ?_⟩
    · intro b
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have := add_le_add (hc_deg (e2.symm b).1) (hQdeg (e2.symm b).2)
      refine this.trans (le_of_eq ?_)
      simp only [Dfun]; ring
    · intro p
      have hcoeffN : ∀ j v, ((P j).map (psi p v)).coeff N = MvPolynomial.eval p (c j) := by
        intro j v
        rw [Polynomial.coeff_map, hcN]
        simp [psi]
      have hnat : ∀ j v, ((P j).map (psi p v)).natDegree ≤ N := fun j v =>
        natDegree_map_le.trans (hPnat j)
      have hzero : ∀ j y, ((P j).map (psi p (0 : Fin d → ℂ))).eval y =
          MvPolynomial.eval p (c j) * y ^ N := by
        intro j y
        have : (P j).map (psi p (0 : Fin d → ℂ)) =
            Polynomial.C (MvPolynomial.eval p (c j)) * X ^ N := by
          ext k
          rw [Polynomial.coeff_map, Polynomial.coeff_C_mul_X_pow]
          rcases lt_trichotomy k N with hk | rfl | hk
          · rw [if_neg hk.ne]
            have hz : ((P j).coeff k).coeff 0 = 0 :=
              (hPhom j k hk.le).coeff_eq_zero (by simp; omega)
            have hz' : MvPolynomial.constantCoeff ((P j).coeff k) = 0 := by
              rw [MvPolynomial.constantCoeff_eq]; exact hz
            simp [psi, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_map, hz']
          · rw [if_pos rfl, hcN]; simp [psi]
          · rw [if_neg hk.ne', coeff_eq_zero_of_natDegree_lt ((hPnat j).trans_lt hk)]; simp
        rw [this]; simp
      have hRv : ∀ v x, psi p v (R x) = resultant ((P x.1).map (psi p v))
          (∑ j, (((x.2 : ℕ)) ^ idx j) • (P j).map (psi p v)) N N := by
        intro v x
        simp only [R]
        rw [← resultant_map_map]
        congr 1
        simp only [Gt, Polynomial.map_sum, map_nsmul']
      constructor
      · rintro ⟨x, hx, hroot⟩
        have hroot' : ∀ j, ((P j).map (psi p (Fin.tail x))).eval (x 0) = 0 := fun j => by
          rw [← eval_split]; exact hroot j
        by_cases hc : ∀ j, MvPolynomial.eval p (c j) = 0
        · intro b; simp [hc]
        push Not at hc
        obtain ⟨j1, hj1⟩ := hc
        have hN : N ≠ 0 := by
          rintro rfl
          have := hroot' j1
          rw [eq_C_of_natDegree_le_zero (hnat j1 _), eval_C, hcoeffN] at this
          exact hj1 this
        have hv : Fin.tail x ≠ 0 := by
          intro hv0
          have := hroot' j1
          rw [hv0, hzero] at this
          rcases mul_eq_zero.mp this with h | h
          · exact hj1 h
          · apply hx
            funext i
            refine Fin.cases ?_ (fun i => ?_) i
            · simpa using (pow_eq_zero_iff hN).mp h
            · exact congrFun hv0 i
        have hQ0 := (hQ p).mp ⟨Fin.tail x, hv, fun xx => by
          show psi p _ (R xx) = 0
          rw [hRv]
          refine res_eq_zero_of_common_root (hnat _ _) ?_ hN (x 0) (hroot' _) ?_
          · exact natDegree_sum_le_of_forall_le _ _
              (fun j _ => (natDegree_smul_le _ _).trans (hnat j _))
          · rw [eval_finsetSum]
            simp [eval_smul, hroot']⟩
        intro b
        simp [hQ0]
      · intro hQall
        by_cases hc : ∀ j, MvPolynomial.eval p (c j) = 0
        · refine ⟨Fin.cons 1 0, ?_, fun j => ?_⟩
          · intro h; have := congrFun h 0; simp at this
          · rw [eval_split]; simp only [Fin.cons_zero, Fin.tail_cons]; rw [hzero, hc]; simp
        push Not at hc
        obtain ⟨j1, hj1⟩ := hc
        have hQ'0 : ∀ b, MvPolynomial.eval p (Q' b) = 0 := by
          intro b
          have := hQall (e2 (j1, b))
          simp only [Equiv.symm_apply_apply, map_mul] at this
          exact (mul_eq_zero.mp this).resolve_left hj1
        obtain ⟨v, hv, hvR⟩ := (hQ p).mpr hQ'0
        obtain ⟨y, hy⟩ := common_root_of_res idx hidx s hidxs (fun j => (P j).map (psi p v)) N
          (fun j => hnat j v) j1 (by rw [hcoeffN]; exact hj1) (fun t ht => by
            have := hvR (j1, ⟨t, by omega⟩)
            change psi p v (R _) = 0 at this
            rw [hRv] at this; exact this)
        refine ⟨Fin.cons y v, fun h => hv ?_, fun j => ?_⟩
        · have := congrArg Fin.tail h; rw [Fin.tail_cons] at this; rw [this]; rfl
        · rw [eval_split]; simp only [Fin.cons_zero, Fin.tail_cons]; exact hy j

end ELim

open ELim in
theorem solution (d : ℕ) :
    ∃ D : ℕ → ℕ, (∀ N, D N ≤ (3 * (N + 1)) ^ (2 ^ (d + 1))) ∧
      ∀ (κ ι : Type) [Fintype ι] (N e : ℕ)
        (G : ι → MvPolynomial (Fin d) (MvPolynomial κ ℂ)),
        (∀ i, ∃ n ≤ N, (G i).IsHomogeneous n) →
        (∀ i m, ((G i).coeff m).totalDegree ≤ e) →
        ∃ (s : ℕ) (Q : Fin s → MvPolynomial κ ℂ),
          (∀ b, (Q b).totalDegree ≤ D N * e) ∧
          ∀ p : κ → ℂ,
            ((∃ v : Fin d → ℂ, v ≠ 0 ∧
                ∀ i, MvPolynomial.eval v (MvPolynomial.map (MvPolynomial.eval p) (G i)) = 0) ↔
              ∀ b, MvPolynomial.eval p (Q b) = 0) := by
  refine ⟨Dfun d, Dfun_le d, ?_⟩
  intro κ ι _ N e G hG hGe
  classical
  choose n hnN hn using hG
  let G' : ι × Fin d → MvPolynomial (Fin d) (MvPolynomial κ ℂ) :=
    fun x => G x.1 * MvPolynomial.X x.2 ^ (N - n x.1)
  have hG'hom : ∀ x, (G' x).IsHomogeneous N := by
    intro x
    have := (hn x.1).mul (MvPolynomial.isHomogeneous_X_pow x.2 (N - n x.1))
    rwa [Nat.add_sub_cancel' (hnN x.1)] at this
  have hG'CD : ∀ x, CD e (G' x) := by
    intro x m
    simp only [G']
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial']
    split_ifs
    · rw [mul_one]; exact hGe _ _
    · simp
  obtain ⟨s, Q, hdeg, hQ⟩ := T d κ (ι × Fin d) N e G' hG'hom hG'CD
  refine ⟨s, Q, hdeg, fun p => ?_⟩
  rw [← hQ p]
  constructor
  · rintro ⟨v, hv, h⟩
    exact ⟨v, hv, fun x => by simp [G', h x.1]⟩
  · rintro ⟨v, hv, h⟩
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hv
    refine ⟨v, hv, fun i => ?_⟩
    have := h (i, a)
    simp only [G', map_mul, map_pow, MvPolynomial.map_X, MvPolynomial.eval_X] at this
    exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero _ ha)
