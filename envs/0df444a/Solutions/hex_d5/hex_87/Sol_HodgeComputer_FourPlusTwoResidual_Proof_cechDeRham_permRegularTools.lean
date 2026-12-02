-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_permRegularTools
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:04:09.120701+00:00
-- url     : https://prove2.me/submissions/562759e3-1455-4ec1-b291-30b858b3f5a9

import Definitions.hex_31.hex_1f.Def_HodgeComputerFormal_CechDeRham_PermRegularTools

set_option autoImplicit false

noncomputable section

open scoped BigOperators Polynomial

namespace HodgeComputer.CechDeRham

universe u v

section Permanence

lemma ideal_map_span_comp {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    {c : ℕ} (t : Fin c → A) (S : Finset (Fin c)) :
    Ideal.span ((f ∘ t) '' (S : Set (Fin c))) =
      Ideal.map f (Ideal.span (t '' (S : Set (Fin c)))) := by
  rw [Ideal.map_span, Set.image_comp]

/-- Permutable regularity is preserved under ring equivalences. -/
theorem IsPermRegular.ringEquiv {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B)
    {c : ℕ} {t : Fin c → A} (ht : IsPermRegular A t) :
    IsPermRegular B (e ∘ t) := by
  intro S i hi y hy
  have hmem : ∀ z : B, z ∈ Ideal.span ((e ∘ t) '' (S : Set (Fin c))) ↔
      e.symm z ∈ Ideal.span (t '' (S : Set (Fin c))) := by
    intro z
    constructor
    · intro hz
      have hmap : e.symm z ∈ Ideal.map e.symm.toRingHom
          (Ideal.span ((e ∘ t) '' (S : Set (Fin c)))) :=
        Ideal.mem_map_of_mem _ hz
      rw [Ideal.map_span, ← Set.image_comp] at hmap
      have hcomp : (⇑e.symm.toRingHom ∘ ⇑e ∘ t) = t := by
        funext k; exact e.symm_apply_apply (t k)
      rwa [hcomp] at hmap
    · intro hz
      have hmap : e (e.symm z) ∈ Ideal.map e.toRingHom (Ideal.span (t '' (S : Set (Fin c)))) :=
        Ideal.mem_map_of_mem _ hz
      rw [e.apply_symm_apply, ← ideal_map_span_comp] at hmap
      exact hmap
  rw [hmem] at hy ⊢
  rw [map_mul] at hy
  dsimp only [Function.comp_apply] at hy
  rw [e.symm_apply_apply] at hy
  exact ht S i hi (e.symm y) hy

/-- Coordinate characterization of extended ideals along a free algebra extension. -/
lemma mem_ideal_map_iff_basis_repr {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {ι : Type*} (b : Module.Basis ι A B) (I : Ideal A) (y : B) :
    y ∈ Ideal.map (algebraMap A B) I ↔ ∀ k : ι, b.repr y k ∈ I := by
  have expand : ∀ z : B, ∑ j ∈ (b.repr z).support, b.repr z j • b j = z := fun z => by
    have h := b.linearCombination_repr z
    rwa [Finsupp.linearCombination_apply, Finsupp.sum] at h
  constructor
  · intro hy
    let J : Ideal B :=
      { carrier := {z : B | ∀ k : ι, b.repr z k ∈ I}
        add_mem' := fun {z w} hz hw k => by
          change b.repr (z + w) k ∈ I
          rw [map_add, Finsupp.add_apply]
          exact I.add_mem (hz k) (hw k)
        zero_mem' := fun k => by
          change b.repr 0 k ∈ I
          rw [map_zero, Finsupp.zero_apply]
          exact I.zero_mem
        smul_mem' := fun r {z} hz k => by
          have hsum : r * z = ∑ j ∈ (b.repr z).support, b.repr z j • (r * b j) := by
            conv_lhs => rw [← expand z]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Algebra.mul_smul_comm]
          change b.repr (r * z) k ∈ I
          rw [hsum, map_sum, show (∑ x ∈ (b.repr z).support, b.repr (b.repr z x • (r * b x))) k =
              ∑ x ∈ (b.repr z).support, b.repr (b.repr z x • (r * b x)) k from
            map_sum (Finsupp.applyAddHom k) _ _]
          refine I.sum_mem fun j _ => ?_
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
          exact I.mul_mem_right _ (hz j) }
    have hle : Ideal.map (algebraMap A B) I ≤ J := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha k
      have h1 : algebraMap A B a = a • (1 : B) := by rw [Algebra.smul_def, mul_one]
      rw [h1, map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact I.mul_mem_right _ ha
    exact hle hy
  · intro hy
    rw [← expand y]
    refine Ideal.sum_mem _ fun k _ => ?_
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_right (b k) _ (Ideal.mem_map_of_mem _ (hy k))

/-- Permutable regularity is preserved along any free algebra extension. -/
theorem IsPermRegular.map_of_basis {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {ι : Type*} (b : Module.Basis ι A B) {c : ℕ} {t : Fin c → A} (ht : IsPermRegular A t) :
    IsPermRegular B (algebraMap A B ∘ t) := by
  intro S i hi y hy
  rw [ideal_map_span_comp, mem_ideal_map_iff_basis_repr b] at hy ⊢
  intro k
  have hk : b.repr (algebraMap A B (t i) * y) k ∈ Ideal.span (t '' (S : Set (Fin c))) := hy k
  rw [← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul] at hk
  exact ht S i hi (b.repr y k) hk

/-- Permutable regularity is preserved under arbitrary localization. -/
theorem IsPermRegular.localization {A : Type u} [CommRing A] (M : Submonoid A)
    (B : Type u) [CommRing B] [Algebra A B] [IsLocalization M B]
    {c : ℕ} {t : Fin c → A} (ht : IsPermRegular A t) :
    IsPermRegular B (algebraMap A B ∘ t) := by
  intro S i hi y hy
  rw [ideal_map_span_comp] at hy ⊢
  set I : Ideal A := Ideal.span (t '' (S : Set (Fin c)))
  obtain ⟨⟨a, s⟩, hys⟩ := IsLocalization.surj M y
  obtain ⟨⟨⟨r, hr⟩, m⟩, hrm⟩ := (IsLocalization.mem_map_algebraMap_iff M B).mp hy
  dsimp only [Function.comp_apply] at hys hrm
  have heq_B : algebraMap A B (t i * (a * (m : A))) = algebraMap A B (r * (s : A)) := by
    calc algebraMap A B (t i * (a * (m : A)))
        = algebraMap A B (t i) * algebraMap A B a * algebraMap A B (m : A) := by
          rw [map_mul, map_mul, mul_assoc]
      _ = algebraMap A B (t i) * (y * algebraMap A B (s : A)) * algebraMap A B (m : A) := by
          rw [← hys]
      _ = (algebraMap A B (t i) * y * algebraMap A B (m : A)) * algebraMap A B (s : A) := by
          ring
      _ = algebraMap A B r * algebraMap A B (s : A) := by rw [hrm]
      _ = algebraMap A B (r * (s : A)) := by rw [map_mul]
  obtain ⟨k, hk⟩ := (IsLocalization.eq_iff_exists M B).mp heq_B
  have hmem : t i * ((k : A) * (m : A) * a) ∈ I := by
    have heq_A : t i * ((k : A) * (m : A) * a) = ((k : A) * (s : A)) * r := by
      have hk' : (k : A) * (t i * (a * (m : A))) = (k : A) * (r * (s : A)) := hk
      calc t i * ((k : A) * (m : A) * a)
          = (k : A) * (t i * (a * (m : A))) := by ring
        _ = (k : A) * (r * (s : A)) := hk'
        _ = ((k : A) * (s : A)) * r := by ring
    rw [heq_A]
    exact I.mul_mem_left _ hr
  have ha' : (k : A) * (m : A) * a ∈ I := ht S i hi _ hmem
  rw [IsLocalization.mem_map_algebraMap_iff M B]
  refine ⟨⟨⟨(k : A) * (m : A) * a, ha'⟩, k * m * s⟩, ?_⟩
  show y * algebraMap A B ((k : A) * (m : A) * (s : A)) =
    algebraMap A B ((k : A) * (m : A) * a)
  calc y * algebraMap A B ((k : A) * (m : A) * (s : A))
      = algebraMap A B (k : A) * algebraMap A B (m : A) * (y * algebraMap A B (s : A)) := by
        rw [map_mul, map_mul]; ring
    _ = algebraMap A B (k : A) * algebraMap A B (m : A) * algebraMap A B a := by rw [hys]
    _ = algebraMap A B ((k : A) * (m : A) * a) := by rw [map_mul, map_mul]

/-- A single regular element forms a length-1 permutable regular sequence. -/
theorem IsPermRegular.of_isRegular {A : Type u} [CommRing A] {a : A} (ha : IsRegular a) :
    IsPermRegular A ![a] := by
  intro S i hi x hx
  have hS : S = ∅ := by
    ext j
    simp only [Finset.notMem_empty, iff_false]
    intro hj
    exact hi (by rwa [Fin.eq_zero i, ← Fin.eq_zero j])
  subst hS
  simp only [Finset.coe_empty, Set.image_empty, Ideal.span_empty, Ideal.mem_bot] at hx ⊢
  rw [Fin.eq_zero i] at hx
  exact ha.left (by simpa using hx)

/-- Any nonzero element of an integral domain forms a length-1 permutable regular sequence. -/
theorem IsPermRegular.of_ne_zero {A : Type u} [CommRing A] [IsDomain A] {a : A} (ha : a ≠ 0) :
    IsPermRegular A ![a] :=
  IsPermRegular.of_isRegular (isRegular_iff_ne_zero.mpr ha)

end Permanence

/-! ## Section 2: `Fin.snoc` Ideal Decomposition Helpers -/

section SnocHelpers

lemma ideal_span_snoc_of_not_mem {A R : Type u} [CommRing A] [CommRing R] (f : A →+* R)
    {c : ℕ} (t : Fin c → A) (u : R) {S : Finset (Fin (c + 1))} (hlast : Fin.last c ∉ S) :
    Ideal.span (Fin.snoc (fun i => f (t i)) u '' (S : Set (Fin (c + 1)))) =
      Ideal.map f (Ideal.span (t '' ((S.preimage Fin.castSucc
        (Fin.castSucc_injective c).injOn : Finset (Fin c)) : Set (Fin c)))) := by
  rw [Ideal.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine Fin.lastCases (fun h => False.elim (hlast h)) (fun j hj => ?_) k hk
    refine ⟨t j, ⟨j, Finset.mem_preimage.mpr hj, rfl⟩, ?_⟩
    exact (Fin.snoc_castSucc (α := fun _ => R) u (fun i => f (t i)) j).symm
  · rintro ⟨a, ⟨j, hj, rfl⟩, rfl⟩
    refine ⟨j.castSucc, Finset.mem_preimage.mp hj, ?_⟩
    exact Fin.snoc_castSucc (α := fun _ => R) u (fun i => f (t i)) j

lemma ideal_span_snoc_of_mem {A R : Type u} [CommRing A] [CommRing R] (f : A →+* R)
    {c : ℕ} (t : Fin c → A) (u : R) {S : Finset (Fin (c + 1))} (hlast : Fin.last c ∈ S) :
    Ideal.span (Fin.snoc (fun i => f (t i)) u '' (S : Set (Fin (c + 1)))) =
      Ideal.span {u} ⊔ Ideal.map f (Ideal.span (t '' ((S.preimage Fin.castSucc
        (Fin.castSucc_injective c).injOn : Finset (Fin c)) : Set (Fin c)))) := by
  have hset : Fin.snoc (fun i => f (t i)) u '' (S : Set (Fin (c + 1))) =
      insert u (f '' (t '' ((S.preimage Fin.castSucc
        (Fin.castSucc_injective c).injOn : Finset (Fin c)) : Set (Fin c)))) := by
    ext x
    constructor
    · rintro ⟨k, hk, rfl⟩
      refine Fin.lastCases ?_ (fun j hj => ?_) k hk
      · intro _
        left
        exact Fin.snoc_last (α := fun _ => R) u (fun i => f (t i))
      · right
        refine ⟨t j, ⟨j, Finset.mem_preimage.mpr hj, rfl⟩, ?_⟩
        exact (Fin.snoc_castSucc (α := fun _ => R) u (fun i => f (t i)) j).symm
    · rintro (hx | ⟨a, ⟨j, hj, rfl⟩, rfl⟩)
      · rw [hx]
        exact ⟨Fin.last c, hlast, Fin.snoc_last (α := fun _ => R) u (fun i => f (t i))⟩
      · exact ⟨j.castSucc, Finset.mem_preimage.mp hj,
          Fin.snoc_castSucc (α := fun _ => R) u (fun i => f (t i)) j⟩
  rw [hset, Ideal.span_insert, Ideal.map_span]

end SnocHelpers

/-! ## Section 3: Appending a Monic Polynomial (`snoc_monic`) -/

section SnocMonic

/-- `q ∈ I · A[X]` iff every coefficient of `q` lies in `I`. -/
lemma mem_ideal_map_C_iff {A : Type u} [CommRing A] (I : Ideal A) (q : A[X]) :
    q ∈ Ideal.map Polynomial.C I ↔ ∀ n : ℕ, q.coeff n ∈ I := by
  constructor
  · intro hq
    have hle : Ideal.map Polynomial.C I ≤
        RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk I)) := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      change (Polynomial.C a).map (Ideal.Quotient.mk I) = 0
      rw [Polynomial.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    have h0 : q.map (Ideal.Quotient.mk I) = 0 := hle hq
    intro n
    have hn : (q.map (Ideal.Quotient.mk I)).coeff n = 0 := by rw [h0, Polynomial.coeff_zero]
    rw [Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem] at hn
    exact hn
  · intro hq
    rw [q.as_sum_support_C_mul_X_pow]
    refine Ideal.sum_mem _ fun n _ => ?_
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hq n))

lemma mem_ideal_map_C_iff_map_eq_zero {A : Type u} [CommRing A] (I : Ideal A) (q : A[X]) :
    q ∈ Ideal.map Polynomial.C I ↔ q.map (Ideal.Quotient.mk I) = 0 := by
  rw [mem_ideal_map_C_iff]
  constructor
  · intro h
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact h n
  · intro h n
    have hn : (q.map (Ideal.Quotient.mk I)).coeff n = 0 := by rw [h, Polynomial.coeff_zero]
    rwa [Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem] at hn

lemma mem_span_sup_map_C_iff_dvd {A : Type u} [CommRing A] (I : Ideal A) (p q : A[X]) :
    q ∈ Ideal.span {p} ⊔ Ideal.map Polynomial.C I ↔
      p.map (Ideal.Quotient.mk I) ∣ q.map (Ideal.Quotient.mk I) := by
  constructor
  · intro hq
    rw [Submodule.mem_sup] at hq
    obtain ⟨u, hu, v, hv, rfl⟩ := hq
    rw [Ideal.mem_span_singleton] at hu
    obtain ⟨g, rfl⟩ := hu
    rw [mem_ideal_map_C_iff_map_eq_zero] at hv
    refine ⟨g.map (Ideal.Quotient.mk I), ?_⟩
    rw [Polynomial.map_add, Polynomial.map_mul, hv, add_zero]
  · rintro ⟨g0, hg0⟩
    obtain ⟨g, rfl⟩ := Polynomial.map_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective g0
    have hv : q - p * g ∈ Ideal.map Polynomial.C I := by
      rw [mem_ideal_map_C_iff_map_eq_zero, Polynomial.map_sub, Polynomial.map_mul, hg0, sub_self]
    have hq : q = p * g + (q - p * g) := by ring
    rw [hq]
    exact Submodule.add_mem_sup (Ideal.mem_span_singleton.mpr ⟨g, rfl⟩) hv

/-- **Inductive monic-polynomial regularity:** if `t : Fin c → A` is permutably regular in `A`
and `p : A[X]` is monic, then `(C (t 0), …, C (t (c-1)), p)` is permutably regular in `A[X]`. -/
theorem IsPermRegular.snoc_monic {A : Type u} [CommRing A] {c : ℕ} {t : Fin c → A}
    (ht : IsPermRegular A t) {p : A[X]} (hp : p.Monic) :
    IsPermRegular A[X] (Fin.snoc (fun i => Polynomial.C (t i)) p) := by
  intro S i hi q hq
  let S' : Finset (Fin c) := S.preimage Fin.castSucc (Fin.castSucc_injective c).injOn
  let I : Ideal A := Ideal.span (t '' (S' : Set (Fin c)))
  let π : A →+* A ⧸ I := Ideal.Quotient.mk I
  refine Fin.lastCases ?_ (fun j => ?_) i hi hq
  · -- Case 1: `i = Fin.last c`, hence `Fin.last c ∉ S`.
    intro hlast hq
    rw [Fin.snoc_last] at hq
    rw [ideal_span_snoc_of_not_mem Polynomial.C t p hlast] at hq ⊢
    rw [mem_ideal_map_C_iff_map_eq_zero] at hq ⊢
    rw [Polynomial.map_mul] at hq
    exact (hp.map π).isRegular.left (by simpa using hq)
  · -- Case 2 & 3: `i = j.castSucc`, so `j ∉ S'`.
    intro hj hq
    have hj' : j ∉ S' := fun h => hj (Finset.mem_preimage.mp h)
    rw [Fin.snoc_castSucc] at hq
    by_cases hlast : Fin.last c ∈ S
    · -- Case 3: `Fin.last c ∈ S`, divide `q` by monic `p`.
      rw [ideal_span_snoc_of_mem Polynomial.C t p hlast] at hq ⊢
      by_cases hnt : Nontrivial (A ⧸ I)
      · have : Nontrivial A :=
          Function.Surjective.nontrivial (Ideal.Quotient.mk_surjective (I := I))
        let r : A[X] := q %ₘ p
        let g : A[X] := q /ₘ p
        have hq_eq : r + p * g = q := Polynomial.modByMonic_add_div q p
        have hpg : p * g ∈ Ideal.span {p} ⊔ Ideal.map Polynomial.C I :=
          Ideal.mem_sup_left (Ideal.mem_span_singleton.mpr ⟨g, rfl⟩)
        have htr : Polynomial.C (t j) * r ∈ Ideal.span {p} ⊔ Ideal.map Polynomial.C I := by
          have hsub : Polynomial.C (t j) * r =
              Polynomial.C (t j) * q - p * (Polynomial.C (t j) * g) := by
            rw [← hq_eq]; ring
          rw [hsub]
          exact Ideal.sub_mem (Ideal.span {p} ⊔ Ideal.map Polynomial.C I) hq
            (Submodule.mem_sup_left (Ideal.mem_span_singleton.mpr ⟨Polynomial.C (t j) * g, rfl⟩))
        have hdvd : p.map π ∣ (Polynomial.C (t j) * r).map π :=
          (mem_span_sup_map_C_iff_dvd I p _).mp htr
        have hzero : (Polynomial.C (t j) * r).map π = 0 := by
          by_contra hne
          obtain ⟨s, hs⟩ := hdvd
          have hsne : s ≠ 0 := fun h0 => hne (by rw [hs, h0, mul_zero])
          have hdeg_p : (p.map π).degree = p.degree := by
            apply Polynomial.degree_map_eq_of_leadingCoeff_ne_zero
            rw [hp.leadingCoeff, map_one]
            exact one_ne_zero
          have hlt : ((Polynomial.C (t j) * r).map π).degree < (p.map π).degree := by
            calc ((Polynomial.C (t j) * r).map π).degree
                ≤ (Polynomial.C (t j) * r).degree := Polynomial.degree_map_le
              _ ≤ (Polynomial.C (t j)).degree + r.degree := Polynomial.degree_mul_le _ _
              _ ≤ r.degree := add_le_of_nonpos_left Polynomial.degree_C_le
              _ < p.degree := Polynomial.degree_modByMonic_lt q hp
              _ = (p.map π).degree := hdeg_p.symm
          have hge : (p.map π).degree ≤ ((Polynomial.C (t j) * r).map π).degree := by
            rw [hs, mul_comm, (hp.map π).degree_mul, add_comm]
            exact le_add_of_nonneg_right (Polynomial.zero_le_degree_iff.mpr hsne)
          exact not_lt_of_ge hge hlt
        have hr_mem : r ∈ Ideal.map Polynomial.C I := by
          rw [mem_ideal_map_C_iff]
          intro n
          have htn : (Polynomial.C (t j) * r).coeff n ∈ I :=
            (mem_ideal_map_C_iff I _).mp ((mem_ideal_map_C_iff_map_eq_zero I _).mpr hzero) n
          rw [Polynomial.coeff_C_mul] at htn
          exact ht S' j hj' (r.coeff n) htn
        rw [← hq_eq]
        exact Ideal.add_mem _ (Ideal.mem_sup_right hr_mem) hpg
      · rw [not_nontrivial_iff_subsingleton] at hnt
        rw [mem_span_sup_map_C_iff_dvd]
        refine ⟨0, ?_⟩
        exact Subsingleton.elim _ _
    · -- Case 2: `Fin.last c ∉ S`, coefficient-wise.
      rw [ideal_span_snoc_of_not_mem Polynomial.C t p hlast] at hq ⊢
      rw [mem_ideal_map_C_iff] at hq ⊢
      intro n
      have hn := hq n
      rw [Polynomial.coeff_C_mul] at hn
      exact ht S' j hj' (q.coeff n) hn

end SnocMonic

/-! ## Section 4: Ramified Cubic Cover (`snoc_cube`) -/

section SnocCube

private lemma cube_repr_u_mul {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {h : A} {u : R} (hu : u ^ 3 = -(algebraMap A R h))
    (b : Module.Basis (Fin 3) A R) (hb : ∀ k : Fin 3, b k = ![1, u, u ^ 2] k) (x : R) :
    b.repr (u * x) 0 = -h * b.repr x 2 ∧
      b.repr (u * x) 1 = b.repr x 0 ∧
      b.repr (u * x) 2 = b.repr x 1 := by
  have hx : x = b.repr x 0 • b 0 + b.repr x 1 • b 1 + b.repr x 2 • b 2 := by
    have hs := (b.sum_repr x).symm
    rw [Fin.sum_univ_three] at hs
    exact hs
  have hux : u * x = (-h * b.repr x 2) • b 0 + b.repr x 0 • b 1 + b.repr x 1 • b 2 := by
    conv_lhs => rw [hx]
    simp only [hb 0, hb 1, hb 2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Algebra.smul_def, map_mul, map_neg]
    have hu3 : u * u ^ 2 = -(algebraMap A R h) := by
      have : u * u ^ 2 = u ^ 3 := by ring
      rw [this, hu]
    calc u * (algebraMap A R (b.repr x 0) * 1 + algebraMap A R (b.repr x 1) * u +
            algebraMap A R (b.repr x 2) * u ^ 2)
        = algebraMap A R (b.repr x 2) * (u * u ^ 2) +
            algebraMap A R (b.repr x 0) * u + algebraMap A R (b.repr x 1) * u ^ 2 := by ring
      _ = -(algebraMap A R h) * algebraMap A R (b.repr x 2) * 1 +
            algebraMap A R (b.repr x 0) * u + algebraMap A R (b.repr x 1) * u ^ 2 := by
          rw [hu3]; ring
  rw [hux]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [map_add, map_smul, b.repr_self]

private lemma cube_repr_mul_zero {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {h : A} {u : R} (hu : u ^ 3 = -(algebraMap A R h))
    (b : Module.Basis (Fin 3) A R) (hb : ∀ k : Fin 3, b k = ![1, u, u ^ 2] k) (r x : R) :
    b.repr (r * x) 0 =
      b.repr r 0 * b.repr x 0 - h * (b.repr r 1 * b.repr x 2 + b.repr r 2 * b.repr x 1) := by
  have expand : ∀ z : R, z = b.repr z 0 • b 0 + b.repr z 1 • b 1 + b.repr z 2 • b 2 := fun z => by
    have hs := (b.sum_repr z).symm
    rw [Fin.sum_univ_three] at hs
    exact hs
  have hrx : r * x =
      (b.repr r 0 * b.repr x 0 - h * (b.repr r 1 * b.repr x 2 + b.repr r 2 * b.repr x 1)) • b 0 +
      (b.repr r 0 * b.repr x 1 + b.repr r 1 * b.repr x 0 - h * (b.repr r 2 * b.repr x 2)) • b 1 +
      (b.repr r 0 * b.repr x 2 + b.repr r 1 * b.repr x 1 + b.repr r 2 * b.repr x 0) • b 2 := by
    conv_lhs => rw [expand r, expand x]
    simp only [hb 0, hb 1, hb 2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Algebra.smul_def, map_add, map_sub, map_mul]
    have hu4 : u ^ 2 * u ^ 2 = -(algebraMap A R h) * u := by
      calc u ^ 2 * u ^ 2 = u ^ 3 * u := by ring
        _ = -(algebraMap A R h) * u := by rw [hu]
    have hu3 : u * u ^ 2 = -(algebraMap A R h) := by
      calc u * u ^ 2 = u ^ 3 := by ring
        _ = -(algebraMap A R h) := hu
    have hu3' : u ^ 2 * u = -(algebraMap A R h) := by rw [mul_comm, hu3]
    linear_combination
      (algebraMap A R (b.repr r 1) * algebraMap A R (b.repr x 2)) * hu3 +
      (algebraMap A R (b.repr r 2) * algebraMap A R (b.repr x 1)) * hu3' +
      (algebraMap A R (b.repr r 2) * algebraMap A R (b.repr x 2)) * hu4
  rw [hrx]
  simp [map_add, map_smul, b.repr_self]

private lemma cube_mem_sup_iff {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {h : A} {u : R} (hu : u ^ 3 = -(algebraMap A R h))
    (b : Module.Basis (Fin 3) A R) (hb : ∀ k : Fin 3, b k = ![1, u, u ^ 2] k)
    (I : Ideal A) (x : R) :
    x ∈ Ideal.span {u} ⊔ Ideal.map (algebraMap A R) I ↔
      b.repr x 0 ∈ Ideal.span {h} ⊔ I := by
  let K : Ideal A := Ideal.span {h} ⊔ I
  constructor
  · intro hx
    let J : Ideal R :=
      { carrier := {z : R | b.repr z 0 ∈ K}
        add_mem' := fun {z w} hz hw => by
          change b.repr (z + w) 0 ∈ K
          rw [map_add, Finsupp.add_apply]
          exact K.add_mem hz hw
        zero_mem' := by
          change b.repr 0 0 ∈ K
          rw [map_zero b.repr, Finsupp.zero_apply]
          exact K.zero_mem
        smul_mem' := fun r {z} hz => by
          change b.repr (r * z) 0 ∈ K
          rw [cube_repr_mul_zero hu b hb r z]
          refine K.sub_mem (K.mul_mem_left _ hz) ?_
          exact K.mul_mem_right _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self h)) }
    have hle : Ideal.span {u} ⊔ Ideal.map (algebraMap A R) I ≤ J := by
      refine sup_le ?_ ?_
      · rw [Ideal.span_singleton_le_iff_mem]
        change b.repr u 0 ∈ K
        have hu_eq : u = b 1 := (hb 1).symm
        rw [hu_eq, b.repr_self]
        simp [K.zero_mem]
      · rw [Ideal.map_le_iff_le_comap]
        intro a ha
        change b.repr (algebraMap A R a) 0 ∈ K
        have ha_eq : algebraMap A R a = a • b 0 := by
          rw [hb 0, Matrix.cons_val_zero, Algebra.smul_def, mul_one]
        rw [ha_eq, map_smul, Finsupp.smul_apply, b.repr_self]
        simp only [Finsupp.single_eq_same, smul_eq_mul, mul_one]
        exact Ideal.mem_sup_right ha
    exact hle hx
  · intro hx
    rw [Submodule.mem_sup] at hx
    obtain ⟨v, hv, r, hr, hsum⟩ := hx
    rw [Ideal.mem_span_singleton] at hv
    obtain ⟨s, rfl⟩ := hv
    have hx_exp : x = b.repr x 0 • b 0 + b.repr x 1 • b 1 + b.repr x 2 • b 2 := by
      have hs := (b.sum_repr x).symm
      rw [Fin.sum_univ_three] at hs
      exact hs
    have hdecomp : x = u * (-(algebraMap A R s * u ^ 2) + algebraMap A R (b.repr x 1) +
        algebraMap A R (b.repr x 2) * u) + algebraMap A R r := by
      conv_lhs => rw [hx_exp, ← hsum]
      simp only [hb 0, hb 1, hb 2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Algebra.smul_def, map_add, map_mul]
      linear_combination algebraMap A R s * hu
    rw [hdecomp]
    exact Ideal.add_mem _
      (Ideal.mem_sup_left (Ideal.mem_span_singleton.mpr ⟨_, rfl⟩))
      (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hr))

/-- **Ramified cyclic cubic cover regularity:** if `(t 0, …, t (c-1), h)` is permutably regular
in `A` and `R` is a free `A`-algebra with basis `![1, u, u ^ 2]` and `u ^ 3 = -h`, then
`(t 0, …, t (c-1), u)` is permutably regular in `R`. -/
theorem IsPermRegular.snoc_cube {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {c : ℕ} {t : Fin c → A} {h : A} (ht : IsPermRegular A (Fin.snoc t h))
    {u : R} (hu : u ^ 3 = -(algebraMap A R h))
    (b : Module.Basis (Fin 3) A R) (hb : ∀ k : Fin 3, b k = ![1, u, u ^ 2] k) :
    IsPermRegular R (Fin.snoc (fun i => algebraMap A R (t i)) u) := by
  intro S i hi x hx
  let S' : Finset (Fin c) := S.preimage Fin.castSucc (Fin.castSucc_injective c).injOn
  let S_A : Finset (Fin (c + 1)) := S'.map ⟨Fin.castSucc, Fin.castSucc_injective c⟩
  let I : Ideal A := Ideal.span (t '' (S' : Set (Fin c)))
  have hS_A_not_last : Fin.last c ∉ S_A := by
    simp only [S_A, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
    intro j _
    exact Fin.castSucc_ne_last j
  have hS_A_pre : S_A.preimage Fin.castSucc (Fin.castSucc_injective c).injOn = S' := by
    ext j
    simp [S_A]
  have hI_eq : Ideal.span (Fin.snoc t h '' (S_A : Set (Fin (c + 1)))) = I := by
    have h1 := ideal_span_snoc_of_not_mem (RingHom.id A) t h hS_A_not_last
    simpa [hS_A_pre, Ideal.map_id] using h1
  have hIh_eq : Ideal.span (Fin.snoc t h '' ((insert (Fin.last c) S_A : Finset (Fin (c + 1))) :
      Set (Fin (c + 1)))) = Ideal.span {h} ⊔ I := by
    have hpre : (insert (Fin.last c) S_A).preimage Fin.castSucc
        (Fin.castSucc_injective c).injOn = S' := by
      ext j
      simp [S_A, Fin.castSucc_ne_last]
    have h1 := ideal_span_snoc_of_mem (RingHom.id A) t h (Finset.mem_insert_self (Fin.last c) S_A)
    simpa [hpre, Ideal.map_id] using h1
  refine Fin.lastCases ?_ (fun j => ?_) i hi hx
  · -- Case 1: `i = Fin.last c`, so `Fin.last c ∉ S` and `T i = u`.
    intro hlast hx
    rw [Fin.snoc_last] at hx
    rw [ideal_span_snoc_of_not_mem (algebraMap A R) t u hlast,
      mem_ideal_map_iff_basis_repr b] at hx ⊢
    obtain ⟨h0, h1, h2⟩ := cube_repr_u_mul hu b hb x
    have hx0 : -h * b.repr x 2 ∈ I := h0 ▸ hx 0
    have hx1 : b.repr x 0 ∈ I := h1 ▸ hx 1
    have hx2 : b.repr x 1 ∈ I := h2 ▸ hx 2
    have hmul : h * b.repr x 2 ∈ I := by
      have : h * b.repr x 2 = -(-h * b.repr x 2) := by ring
      rw [this]
      exact I.neg_mem hx0
    have hx3 : b.repr x 2 ∈ I := by
      rw [← hI_eq] at hmul ⊢
      have hmul' : Fin.snoc (α := fun _ => A) t h (Fin.last c) * b.repr x 2 ∈
          Ideal.span (Fin.snoc t h '' (S_A : Set (Fin (c + 1)))) := by
        simpa [Fin.snoc_last] using hmul
      exact ht S_A (Fin.last c) hS_A_not_last (b.repr x 2) hmul'
    intro k
    fin_cases k
    · exact hx1
    · exact hx2
    · exact hx3
  · -- Case 2 & 3: `i = j.castSucc`, so `j ∉ S'`.
    intro hj hx
    have hj' : j ∉ S' := fun hm => hj (Finset.mem_preimage.mp hm)
    have hjA : j.castSucc ∉ S_A := by
      simp [S_A, hj']
    rw [Fin.snoc_castSucc] at hx
    by_cases hlast : Fin.last c ∈ S
    · -- Case 3: `Fin.last c ∈ S`.
      rw [ideal_span_snoc_of_mem (algebraMap A R) t u hlast, cube_mem_sup_iff hu b hb] at hx ⊢
      rw [← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul] at hx
      change t j * b.repr x 0 ∈ Ideal.span {h} ⊔ I at hx
      change b.repr x 0 ∈ Ideal.span {h} ⊔ I
      rw [← hIh_eq] at hx ⊢
      have hjIns : j.castSucc ∉ insert (Fin.last c) S_A := by
        simp [hjA, Fin.castSucc_ne_last]
      have hx' : Fin.snoc (α := fun _ => A) t h j.castSucc * b.repr x 0 ∈
          Ideal.span (Fin.snoc t h '' ((insert (Fin.last c) S_A : Finset (Fin (c + 1))) :
            Set (Fin (c + 1)))) := by
        simpa [Fin.snoc_castSucc] using hx
      exact ht (insert (Fin.last c) S_A) j.castSucc hjIns (b.repr x 0) hx'
    · -- Case 2: `Fin.last c ∉ S`.
      rw [ideal_span_snoc_of_not_mem (algebraMap A R) t u hlast,
        mem_ideal_map_iff_basis_repr b] at hx ⊢
      intro k
      have hk := hx k
      rw [← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul] at hk
      change t j * b.repr x k ∈ I at hk
      change b.repr x k ∈ I
      rw [← hI_eq] at hk ⊢
      have hk' : Fin.snoc (α := fun _ => A) t h j.castSucc * b.repr x k ∈
          Ideal.span (Fin.snoc t h '' (S_A : Set (Fin (c + 1)))) := by
        simpa [Fin.snoc_castSucc] using hk
      exact ht S_A j.castSucc hjA (b.repr x k) hk'

end SnocCube

/-! ## Section 5: Length-2 Coprime Regularity in Domains / UFDs -/

section LengthTwo

/-- In an integral domain, two nonzero elements `a, b` satisfying `a * x = b * y → b ∣ x`
form a permutable regular sequence `![a, b]`. -/
theorem IsPermRegular.of_coprime_mul {A : Type u} [CommRing A] [IsDomain A]
    {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) (hab : ∀ x y : A, a * x = b * y → b ∣ x) :
    IsPermRegular A ![a, b] := by
  intro S i hi x hx
  have hba : ∀ u v : A, b * u = a * v → a ∣ u := by
    intro u v huv
    obtain ⟨q, hq⟩ := hab v u huv.symm
    refine ⟨q, mul_left_cancel₀ hb ?_⟩
    calc b * u = a * v := huv
      _ = a * (b * q) := by rw [hq]
      _ = b * (a * q) := by ring
  fin_cases i
  · -- `i = 0`, `![a, b] 0 = a`, so `0 ∉ S`.
    have hi0 : (0 : Fin 2) ∉ S := hi
    change a * x ∈ Ideal.span (![a, b] '' (S : Set (Fin 2))) at hx
    by_cases h1 : (1 : Fin 2) ∈ S
    · have hS : S = {1} := by
        ext k; fin_cases k <;> simp [hi0, h1]
      subst hS
      simp only [Finset.coe_singleton, Set.image_singleton, Matrix.cons_val_one,
        Matrix.cons_val_zero, Ideal.mem_span_singleton] at hx ⊢
      obtain ⟨y, hy⟩ := hx
      exact hab x y hy
    · have hS : S = ∅ := by
        ext k; fin_cases k <;> simp [hi0, h1]
      subst hS
      simp only [Finset.coe_empty, Set.image_empty, Ideal.span_empty, Ideal.mem_bot] at hx ⊢
      exact (mul_eq_zero.mp hx).resolve_left ha
  · -- `i = 1`, `![a, b] 1 = b`, so `1 ∉ S`.
    have hi1 : (1 : Fin 2) ∉ S := hi
    change b * x ∈ Ideal.span (![a, b] '' (S : Set (Fin 2))) at hx
    by_cases h0 : (0 : Fin 2) ∈ S
    · have hS : S = {0} := by
        ext k; fin_cases k <;> simp [hi1, h0]
      subst hS
      simp only [Finset.coe_singleton, Set.image_singleton, Matrix.cons_val_zero,
        Ideal.mem_span_singleton] at hx ⊢
      obtain ⟨y, hy⟩ := hx
      exact hba x y hy
    · have hS : S = ∅ := by
        ext k; fin_cases k <;> simp [hi1, h0]
      subst hS
      simp only [Finset.coe_empty, Set.image_empty, Ideal.span_empty, Ideal.mem_bot] at hx ⊢
      exact (mul_eq_zero.mp hx).resolve_left hb

/-- In a UFD (integral domain with `UniqueFactorizationMonoid`), two nonzero relatively prime
elements form a permutable regular sequence `![a, b]`. -/
theorem IsPermRegular.of_isRelPrime {A : Type u} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) (hab : IsRelPrime a b) :
    IsPermRegular A ![a, b] :=
  IsPermRegular.of_coprime_mul ha hb fun _ y hxy =>
    hab.symm.dvd_of_dvd_mul_left ⟨y, hxy⟩

end LengthTwo

end HodgeComputer.CechDeRham

end

universe u v

theorem solution : HodgeComputer.CechDeRham.PermRegularToolsBundle.{u, v} where
  ringEquiv := fun {_ _} _ _ e {_ _} ht =>
    HodgeComputer.CechDeRham.IsPermRegular.ringEquiv e ht
  map_of_basis := fun {_ _} _ _ _ {_} b {_ _} ht =>
    HodgeComputer.CechDeRham.IsPermRegular.map_of_basis b ht
  localization := fun {_} _ M B _ _ _ {_ _} ht =>
    HodgeComputer.CechDeRham.IsPermRegular.localization M B ht
  of_isRegular := fun {_} _ {_} ha =>
    HodgeComputer.CechDeRham.IsPermRegular.of_isRegular ha
  of_ne_zero := fun {_} _ _ {_} ha =>
    HodgeComputer.CechDeRham.IsPermRegular.of_ne_zero ha
  mem_ideal_map_C_iff := fun {_} _ I q =>
    HodgeComputer.CechDeRham.mem_ideal_map_C_iff I q
  mem_ideal_map_C_iff_map_eq_zero := fun {_} _ I q =>
    HodgeComputer.CechDeRham.mem_ideal_map_C_iff_map_eq_zero I q
  mem_span_sup_map_C_iff_dvd := fun {_} _ I p q =>
    HodgeComputer.CechDeRham.mem_span_sup_map_C_iff_dvd I p q
  snoc_monic := fun {_} _ {_ _} ht {_} hp =>
    HodgeComputer.CechDeRham.IsPermRegular.snoc_monic ht hp
  snoc_cube := fun {_ _} _ _ _ {_ _ _} ht {_} hu b hb =>
    HodgeComputer.CechDeRham.IsPermRegular.snoc_cube ht hu b hb
  of_coprime_mul := fun {_} _ _ {_ _} ha hb hab =>
    HodgeComputer.CechDeRham.IsPermRegular.of_coprime_mul ha hb hab
  of_isRelPrime := fun {_} _ _ _ {_ _} ha hb hab =>
    HodgeComputer.CechDeRham.IsPermRegular.of_isRelPrime ha hb hab
