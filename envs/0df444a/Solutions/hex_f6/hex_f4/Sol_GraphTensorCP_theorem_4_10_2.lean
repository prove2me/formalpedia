-- Prove2me | solution 2 for GraphTensorCP.theorem_4_10
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-18T11:19:37.078409+00:00
-- url     : https://prove2.me/submissions/8b597b5a-e52f-482b-be1e-2e475e711f5c

import Mathlib
import Definitions.hex_2b.hex_a0.Def_mme_tensor
import Definitions.hex_c9.hex_ba.Def_mme_degeneration
import Definitions.hex_30.hex_20.Def_mme_tensor_rank
import Definitions.hex_8f.hex_c5.Def_mme_tensor_quotient
import Definitions.hex_10.hex_e6.Def_mme_rank_bridge
import Definitions.hex_13.hex_e3.Def_mme_duality
import Definitions.hex_95.hex_78.Def_mme_flattening
import Definitions.hex_25.hex_5a.Def_mme_permutation
import Definitions.hex_00.hex_f1.Def_GraphTensorCP_polyMulTensor
import Definitions.hex_e5.hex_3d.Def_GraphTensorCP_specWeight
import Definitions.hex_46.hex_37.Def_GraphTensorCP_IsAlignedPartialSum
import Definitions.hex_8a.hex_f8.Def_GraphTensorCP_wt
import Definitions.hex_46.hex_59.Def_GraphTensorCP_profile

universe u

open PiTensorProduct TensorProduct BigOperators Filter Finset.HasAntidiagonal

namespace GTCP34Sol


open MME GraphTensorCP

/-! ### 1. PolyFamily Combinators & Bini Extraction -/

lemma sum_antidiagonalTuple_zero {M : Type*} [AddCommMonoid M] {d : ℕ} (f : (Fin d → ℕ) → M) :
    (Finset.Nat.antidiagonalTuple d 0).sum f = f (fun _ => 0) := by
  have heq : Finset.Nat.antidiagonalTuple d 0 = {fun _ => 0} := by
    ext x
    simp only [Finset.Nat.mem_antidiagonalTuple, Finset.mem_singleton, funext_iff]
    constructor
    · intro hx i
      have hle := Finset.single_le_sum (fun j _ => Nat.zero_le (x j)) (Finset.mem_univ i)
      omega
    · intro hx
      simp [hx]
  rw [heq, Finset.sum_singleton]

lemma card_antidiagonalTuple (d n : ℕ) (hd : 1 ≤ d) :
    (Finset.Nat.antidiagonalTuple d n).card = (n + d - 1).choose (d - 1) := by
  induction d generalizing n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · have h1 : Finset.Nat.antidiagonalTuple 1 n = {fun _ => n} := by
        ext x
        simp [funext_iff]
      rw [h1, Finset.card_singleton]
      simp
    · let S₁ := {x : Fin (m + 2) → ℕ // x ∈ Finset.Nat.antidiagonalTuple (m + 2) n}
      let S₂ := Σ ni : {ni : ℕ × ℕ // ni ∈ antidiagonal n},
        {y : Fin (m + 1) → ℕ // y ∈ Finset.Nat.antidiagonalTuple (m + 1) ni.1.2}
      let e : S₁ ≃ S₂ :=
        { toFun := fun ⟨x, hx⟩ =>
            ⟨⟨(x 0, ∑ i : Fin (m + 1), x i.succ), mem_antidiagonal.mpr <| by
              have hs := Finset.Nat.mem_antidiagonalTuple.mp hx
              rwa [Fin.sum_univ_succ] at hs⟩,
             ⟨fun i => x i.succ, Finset.Nat.mem_antidiagonalTuple.mpr rfl⟩⟩
          invFun := fun ⟨ni, y⟩ =>
            ⟨Fin.cons ni.1.1 y.1, Finset.Nat.mem_antidiagonalTuple.mpr <| by
              rw [Fin.sum_univ_succ]
              simp only [Fin.cons_zero, Fin.cons_succ]
              rw [Finset.Nat.mem_antidiagonalTuple.mp y.2]
              exact mem_antidiagonal.mp ni.2⟩
          left_inv := fun ⟨x, _⟩ => by
            ext i
            refine Fin.cases rfl (fun j => rfl) i
          right_inv := fun ⟨⟨⟨a, b⟩, hab⟩, ⟨y, hy⟩⟩ => by
            have hy_sum : ∑ i : Fin (m + 1), y i = b := Finset.Nat.mem_antidiagonalTuple.mp hy
            have hfn : (fun i : Fin (m + 1) => @Fin.cons (m + 1) (fun _ => ℕ) a y i.succ) = y :=
              funext (Fin.cons_succ (α := fun _ => ℕ) a y)
            have h1 : (@Fin.cons (m + 1) (fun _ => ℕ) a y 0,
                ∑ i : Fin (m + 1), @Fin.cons (m + 1) (fun _ => ℕ) a y i.succ) = (a, b) := by
              simp [hy_sum]
            refine Sigma.ext (Subtype.ext h1) ?_
            refine (Subtype.heq_iff_coe_eq (fun _ => by
              dsimp; simp [hy_sum])).mpr hfn }
      have hc := Fintype.card_congr e
      rw [Fintype.card_coe, Fintype.card_sigma] at hc
      rw [hc]
      have hsum : ∑ ni : {ni : ℕ × ℕ // ni ∈ antidiagonal n},
          Fintype.card {y : Fin (m + 1) → ℕ // y ∈ Finset.Nat.antidiagonalTuple (m + 1) ni.1.2} =
          ∑ ni ∈ antidiagonal n, (ni.2 + m).choose m := by
        rw [← Finset.sum_attach (antidiagonal n)
          (fun ni : ℕ × ℕ => (ni.2 + m).choose m)]
        refine Finset.sum_congr rfl fun ni _ => ?_
        rw [Fintype.card_coe, ih ni.1.2 (by omega)]
        congr 1
      rw [hsum, Finset.Nat.antidiagonal_eq_map', Finset.sum_map]
      exact (Nat.sum_range_add_choose n m).trans (by congr 1)

lemma degenerates_of_restrict {K : Type u} [Field K] {d : ℕ} {X Y : TensorObj K d}
    (h : TensorObj.Restrict X Y) : DegeneratesOfOrder X Y 0 := by
  obtain ⟨f, hf⟩ := h
  refine ⟨PolyFamily.ofRestrict f, fun k hk => absurd hk (Nat.not_lt_zero k), ?_⟩
  dsimp [PolyFamily.coeff, PolyFamily.ofRestrict]
  rw [sum_antidiagonalTuple_zero]
  simpa using hf

noncomputable def finsuppConv {A B C : Type*} [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid C]
    (mul : A →+ B →+ C) (f : ℕ →₀ A) (g : ℕ →₀ B) : ℕ →₀ C :=
  f.sum fun a x => g.sum fun b y => Finsupp.single (a + b) (mul x y)

lemma finsuppConv_apply {A B C : Type*} [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid C]
    (mul : A →+ B →+ C) (f : ℕ →₀ A) (g : ℕ →₀ B) (n : ℕ) :
    finsuppConv mul f g n = ∑ ab ∈ antidiagonal n, mul (f ab.1) (g ab.2) := by
  dsimp [finsuppConv]
  simp only [Finsupp.sum_apply, Finsupp.single_apply]
  have hf : ∀ a ∉ f.support, (∑ b ∈ g.support, if a + b = n then mul (f a) (g b) else 0) = 0 :=
    fun a ha => Finset.sum_eq_zero fun b _ => by
      rw [Finsupp.notMem_support_iff.mp ha, map_zero, AddMonoidHom.zero_apply, ite_self]
  have hg : ∀ a, ∀ b ∉ g.support, (if a + b = n then mul (f a) (g b) else 0) = 0 :=
    fun a b hb => by rw [Finsupp.notMem_support_iff.mp hb, map_zero, ite_self]
  calc ∑ a ∈ f.support, ∑ b ∈ g.support, (if a + b = n then mul (f a) (g b) else 0)
      = ∑ a ∈ Finset.range (n + 1), ∑ b ∈ g.support, (if a + b = n then mul (f a) (g b) else 0) := by
        refine (Finset.sum_subset_zero_on_sdiff (s₁ := f.support) (s₂ := f.support ∪ Finset.range (n + 1))
          Finset.subset_union_left (fun a ha => hf a (Finset.mem_sdiff.mp ha).2) fun _ _ => rfl).trans ?_
        refine (Finset.sum_subset_zero_on_sdiff (s₁ := Finset.range (n + 1)) (s₂ := f.support ∪ Finset.range (n + 1))
          Finset.subset_union_right (fun a ha => ?_) fun _ _ => rfl).symm
        have ha' : n + 1 ≤ a := by
          have := (Finset.mem_sdiff.mp ha).2
          rw [Finset.mem_range, not_lt] at this
          exact this
        exact Finset.sum_eq_zero fun b _ => if_neg (by omega)
    _ = ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
          (if a + b = n then mul (f a) (g b) else 0) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        refine (Finset.sum_subset_zero_on_sdiff (s₁ := g.support) (s₂ := g.support ∪ Finset.range (n + 1))
          Finset.subset_union_left (fun b hb => hg a b (Finset.mem_sdiff.mp hb).2) fun _ _ => rfl).trans ?_
        refine (Finset.sum_subset_zero_on_sdiff (s₁ := Finset.range (n + 1)) (s₂ := g.support ∪ Finset.range (n + 1))
          Finset.subset_union_right (fun b hb => ?_) fun _ _ => rfl).symm
        have hb' : n + 1 ≤ b := by
          have := (Finset.mem_sdiff.mp hb).2
          rw [Finset.mem_range, not_lt] at this
          exact this
        exact if_neg (by omega)
    _ = ∑ ab ∈ antidiagonal n, mul (f ab.1) (g ab.2) := by
        rw [← Finset.sum_product']
        rw [← Finset.sum_filter (p := fun ab : ℕ × ℕ => ab.1 + ab.2 = n)]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, mem_antidiagonal]
        omega

lemma sum_antidiagonalTuple_pi_antidiagonal {M : Type*} [AddCommMonoid M]
    (d k : ℕ) (g : (Fin d → ℕ) → (Fin d → ℕ) → M) :
    (∑ j ∈ Finset.Nat.antidiagonalTuple d k,
      ∑ ab : (i : Fin d) → {x : ℕ × ℕ // x ∈ antidiagonal (j i)},
        g (fun i => (ab i).1.1) (fun i => (ab i).1.2)) =
    ∑ kk ∈ antidiagonal k,
      ∑ u ∈ Finset.Nat.antidiagonalTuple d kk.1,
        ∑ v ∈ Finset.Nat.antidiagonalTuple d kk.2, g u v := by
  let S₁ := Σ j : {j : Fin d → ℕ // j ∈ Finset.Nat.antidiagonalTuple d k},
    ((i : Fin d) → {x : ℕ × ℕ // x ∈ antidiagonal (j.1 i)})
  let S₂ := Σ kk : {kk : ℕ × ℕ // kk ∈ antidiagonal k},
    {u : Fin d → ℕ // u ∈ Finset.Nat.antidiagonalTuple d kk.1.1} ×
    {v : Fin d → ℕ // v ∈ Finset.Nat.antidiagonalTuple d kk.1.2}
  let e : S₁ ≃ S₂ :=
    { toFun := fun ⟨j, ab⟩ =>
        ⟨⟨(∑ i, (ab i).1.1, ∑ i, (ab i).1.2), mem_antidiagonal.mpr <| by
          have hj := Finset.Nat.mem_antidiagonalTuple.mp j.2
          have hab : ∀ i, (ab i).1.1 + (ab i).1.2 = j.1 i := fun i =>
            mem_antidiagonal.mp (ab i).2
          rw [← Finset.sum_add_distrib]
          simpa [hab] using hj⟩,
         (⟨fun i => (ab i).1.1, Finset.Nat.mem_antidiagonalTuple.mpr rfl⟩,
          ⟨fun i => (ab i).1.2, Finset.Nat.mem_antidiagonalTuple.mpr rfl⟩)⟩
      invFun := fun ⟨kk, u, v⟩ =>
        ⟨⟨fun i => u.1 i + v.1 i, Finset.Nat.mem_antidiagonalTuple.mpr <| by
          rw [Finset.sum_add_distrib, Finset.Nat.mem_antidiagonalTuple.mp u.2,
            Finset.Nat.mem_antidiagonalTuple.mp v.2]
          exact mem_antidiagonal.mp kk.2⟩,
         fun i => ⟨(u.1 i, v.1 i), mem_antidiagonal.mpr rfl⟩⟩
      left_inv := fun ⟨⟨j, hj⟩, ab⟩ => by
        have hab : ∀ i, (ab i).1.1 + (ab i).1.2 = j i := fun i =>
          mem_antidiagonal.mp (ab i).2
        have hfun : (fun i => (ab i).1.1 + (ab i).1.2) = j := funext hab
        refine Sigma.ext (Subtype.ext hfun) ?_
        refine Function.hfunext rfl fun i₁ i₂ hi => ?_
        subst hi
        exact (Subtype.heq_iff_coe_eq (fun _ => by dsimp only; rw [hab i₁])).mpr rfl
      right_inv := fun ⟨⟨⟨k₁, k₂⟩, hkk⟩, ⟨u, hu⟩, ⟨v, hv⟩⟩ => by
        have h1 : ∑ i, u i = k₁ := Finset.Nat.mem_antidiagonalTuple.mp hu
        have h2 : ∑ i, v i = k₂ := Finset.Nat.mem_antidiagonalTuple.mp hv
        refine Sigma.ext (Subtype.ext (Prod.ext h1 h2)) ?_
        refine heq_of_eqRec_eq (by subst h1 h2; rfl) ?_
        subst h1 h2; rfl }
  have lhs_eq : (∑ j ∈ Finset.Nat.antidiagonalTuple d k,
      ∑ ab : (i : Fin d) → {x : ℕ × ℕ // x ∈ antidiagonal (j i)},
        g (fun i => (ab i).1.1) (fun i => (ab i).1.2)) =
      ∑ x : S₁, g (fun i => (x.2 i).1.1) (fun i => (x.2 i).1.2) := by
    rw [Fintype.sum_sigma]
    refine (Finset.sum_attach (Finset.Nat.antidiagonalTuple d k) (fun j =>
      ∑ ab : (i : Fin d) → {x : ℕ × ℕ // x ∈ antidiagonal (j i)},
        g (fun i => (ab i).1.1) (fun i => (ab i).1.2))).symm
  have rhs_eq : (∑ kk ∈ antidiagonal k,
      ∑ u ∈ Finset.Nat.antidiagonalTuple d kk.1,
        ∑ v ∈ Finset.Nat.antidiagonalTuple d kk.2, g u v) =
      ∑ y : S₂, g y.2.1.1 y.2.2.1 := by
    rw [Fintype.sum_sigma, ← Finset.sum_attach (antidiagonal k)]
    refine Finset.sum_congr rfl fun kk _ => ?_
    rw [Fintype.sum_prod_type, ← Finset.sum_attach (Finset.Nat.antidiagonalTuple d kk.1.1)]
    refine Finset.sum_congr rfl fun u _ => ?_
    exact (Finset.sum_attach (Finset.Nat.antidiagonalTuple d kk.1.2) (fun v => g u.1 v)).symm
  rw [lhs_eq, rhs_eq]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

lemma piTensorProduct_map_sum {K : Type u} [Field K] {d : ℕ}
    {V W : Fin d → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    {ι : Fin d → Type*} [∀ i, Fintype (ι i)]
    (f : ∀ i, ι i → (V i →ₗ[K] W i)) (t : PiTensorProduct K V) :
    PiTensorProduct.map (fun i => ∑ j : ι i, f i j) t =
      ∑ g : (i : Fin d) → ι i, PiTensorProduct.map (fun i => f i (g i)) t := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    simp only [map_smul, PiTensorProduct.map_tprod, LinearMap.sum_apply, ← Finset.smul_sum]
    congr 1
    exact MultilinearMap.map_sum (PiTensorProduct.tprod K) (fun i j => f i j (v i))
  | add x y ihx ihy =>
    simp only [map_add, ihx, ihy, Finset.sum_add_distrib]

private lemma piTensorProduct_map_eq_zero_of_eq_zero {K : Type u} [Field K] {d : ℕ}
    {V W : Fin d → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (f : ∀ i, V i →ₗ[K] W i) {i₀ : Fin d} (h0 : f i₀ = 0) (t : PiTensorProduct K V) :
    PiTensorProduct.map f t = 0 := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    rw [map_smul, PiTensorProduct.map_tprod]
    have hzero : (PiTensorProduct.tprod K) (fun i => f i (v i)) = 0 :=
      MultilinearMap.map_coord_zero (PiTensorProduct.tprod K) i₀ (by simp [h0])
    rw [hzero, smul_zero]
  | add x y ihx ihy => rw [map_add, ihx, ihy, add_zero]

noncomputable def polyFamilyStretch {K : Type u} [Field K] {d : ℕ} {X Y : TensorObj K d}
    (Φ : PolyFamily X Y) (M : ℕ) (_hM : 0 < M) : PolyFamily X Y where
  A i := (Φ.A i).mapDomain (fun b => M * b)

lemma polyFamilyStretch_coeff {K : Type u} [Field K] {d : ℕ} {X Y : TensorObj K d}
    (Φ : PolyFamily X Y) (M : ℕ) (hM : 0 < M) (k : ℕ) :
    (polyFamilyStretch Φ M hM).coeff k =
      if M ∣ k then Φ.coeff (k / M) else 0 := by
  dsimp [PolyFamily.coeff, polyFamilyStretch]
  have hinj : Function.Injective (fun b : ℕ => M * b) := fun a b h =>
    Nat.eq_of_mul_eq_mul_left hM h
  have hmap : ∀ i n, (Φ.A i).mapDomain (fun b => M * b) n =
      if M ∣ n then Φ.A i (n / M) else 0 := fun i n => by
    by_cases hdiv : M ∣ n
    · obtain ⟨q, rfl⟩ := hdiv
      rw [if_pos (dvd_mul_right M q), Nat.mul_div_cancel_left q hM]
      exact Finsupp.mapDomain_apply hinj _ _
    · rw [if_neg hdiv]
      rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨q, rfl⟩
      exact hdiv (dvd_mul_right M q)
  split_ifs with hdiv
  · obtain ⟨q, rfl⟩ := hdiv
    rw [Nat.mul_div_cancel_left q hM]
    let e : {v : Fin d → ℕ // v ∈ Finset.Nat.antidiagonalTuple d q} →
        {j : Fin d → ℕ // j ∈ Finset.Nat.antidiagonalTuple d (M * q)} := fun v =>
      ⟨fun i => M * v.1 i, Finset.Nat.mem_antidiagonalTuple.mpr <| by
        rw [← Finset.mul_sum, Finset.Nat.mem_antidiagonalTuple.mp v.2]⟩
    have he_inj : Function.Injective e := fun v₁ v₂ h => by
      ext i
      have := congrFun (congrArg Subtype.val h) i
      exact hinj this
    have hzero : ∀ j ∈ Finset.Nat.antidiagonalTuple d (M * q),
        j ∉ Set.range (fun v : {v : Fin d → ℕ // v ∈ Finset.Nat.antidiagonalTuple d q} => (e v).1) →
        PiTensorProduct.map (fun i => (Φ.A i).mapDomain (fun b => M * b) (j i)) Y.t = 0 := by
      intro j hj hnot
      have hnd : ∃ i, ¬ M ∣ j i := by
        by_contra hall
        push Not at hall
        let v : Fin d → ℕ := fun i => j i / M
        have hv : v ∈ Finset.Nat.antidiagonalTuple d q := by
          rw [Finset.Nat.mem_antidiagonalTuple]
          have hsum : ∑ i, M * v i = M * q := by
            have heq : ∀ i, M * v i = j i := fun i => Nat.mul_div_cancel' (hall i)
            simp_rw [heq]
            exact Finset.Nat.mem_antidiagonalTuple.mp hj
          rw [← Finset.mul_sum] at hsum
          exact hinj hsum
        exact hnot ⟨⟨v, hv⟩, funext fun i => Nat.mul_div_cancel' (hall i)⟩
      obtain ⟨i₀, hi₀⟩ := hnd
      exact piTensorProduct_map_eq_zero_of_eq_zero _ (by rw [hmap, if_neg hi₀]) Y.t
    have hsub : Finset.univ.image (fun v : {v : Fin d → ℕ // v ∈ Finset.Nat.antidiagonalTuple d q} => (e v).1) ⊆
        Finset.Nat.antidiagonalTuple d (M * q) := by
      intro j hj
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hj
      exact (e v).2
    rw [← Finset.sum_subset hsub (fun j hj hnot => hzero j hj (by simpa using hnot))]
    rw [Finset.sum_image (fun v₁ _ v₂ _ h => he_inj (Subtype.ext h))]
    rw [← Finset.sum_attach (Finset.Nat.antidiagonalTuple d q)]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hfn : (fun i => (Φ.A i).mapDomain (fun b => M * b) ((e v).1 i)) = fun i => Φ.A i (v.1 i) := by
      funext i
      simp [e, hmap, Nat.mul_div_cancel_left _ hM]
    rw [hfn]
  · refine Finset.sum_eq_zero fun j hj => ?_
    have hnd : ∃ i, ¬ M ∣ j i := by
      by_contra hall
      push Not at hall
      exact hdiv (by
        rw [← Finset.Nat.mem_antidiagonalTuple.mp hj]
        exact Finset.dvd_sum fun i _ => hall i)
    obtain ⟨i₀, hi₀⟩ := hnd
    exact piTensorProduct_map_eq_zero_of_eq_zero _ (by rw [hmap, if_neg hi₀]) Y.t

lemma degeneratesOfOrder_trans {K : Type u} [Field K] {d : ℕ} {X Y Z : TensorObj K d}
    {h₁ h₂ : ℕ} (hXY : DegeneratesOfOrder X Y h₁) (hYZ : DegeneratesOfOrder Y Z h₂) :
    DegeneratesOfOrder X Z ((h₁ + 1) * h₂ + h₁) := by
  obtain ⟨Φ₁, h1lt, h1eq⟩ := hXY
  obtain ⟨Φ₂, h2lt, h2eq⟩ := hYZ
  let M := h₁ + 1
  have hM : 0 < M := Nat.succ_pos h₁
  let Φ₂' := polyFamilyStretch Φ₂ M hM
  let compHom (i : Fin d) : (Y.V i →ₗ[K] X.V i) →+ (Z.V i →ₗ[K] Y.V i) →+ (Z.V i →ₗ[K] X.V i) :=
    { toFun := fun L₁ =>
        { toFun := fun L₂ => L₁ ∘ₗ L₂
          map_zero' := LinearMap.comp_zero _
          map_add' := fun x y => by ext z; simp }
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  let Φ : PolyFamily X Z :=
    { A := fun i => finsuppConv (compHom i) (Φ₁.A i) (Φ₂'.A i) }
  have hcoeff : ∀ k : ℕ, Φ.coeff k =
      ∑ kk ∈ antidiagonal k,
        (Finset.Nat.antidiagonalTuple d kk.1).sum fun u =>
          PiTensorProduct.map (fun i => Φ₁.A i (u i)) (Φ₂'.coeff kk.2) := by
    intro k
    dsimp [PolyFamily.coeff, Φ]
    have h1 : ∀ j ∈ Finset.Nat.antidiagonalTuple d k,
        PiTensorProduct.map (fun i => finsuppConv (compHom i) (Φ₁.A i) (Φ₂'.A i) (j i)) Z.t =
        ∑ ab : (i : Fin d) → {x : ℕ × ℕ // x ∈ antidiagonal (j i)},
          PiTensorProduct.map (fun i => Φ₁.A i (ab i).1.1 ∘ₗ Φ₂'.A i (ab i).1.2) Z.t := by
      intro j _
      have hsum : (fun i => finsuppConv (compHom i) (Φ₁.A i) (Φ₂'.A i) (j i)) =
          fun i => ∑ ab : {x : ℕ × ℕ // x ∈ antidiagonal (j i)},
            Φ₁.A i ab.1.1 ∘ₗ Φ₂'.A i ab.1.2 := by
        ext i x
        rw [finsuppConv_apply, ← Finset.sum_attach (antidiagonal (j i))]
        simp [compHom]
      rw [hsum]
      exact piTensorProduct_map_sum _ Z.t
    rw [Finset.sum_congr rfl h1]
    have hsplit := sum_antidiagonalTuple_pi_antidiagonal d k (fun u v =>
      PiTensorProduct.map (fun i => Φ₁.A i (u i) ∘ₗ Φ₂'.A i (v i)) Z.t)
    rw [hsplit]
    refine Finset.sum_congr rfl fun kk _ => ?_
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
  refine ⟨Φ, fun k hk => ?_, ?_⟩
  · rw [hcoeff k]
    refine Finset.sum_eq_zero fun kk hkk => ?_
    have hkk_eq := mem_antidiagonal.mp hkk
    rw [polyFamilyStretch_coeff]
    split_ifs with hdiv
    · obtain ⟨q, hq⟩ := hdiv
      by_cases hqh : q < h₂
      · rw [hq, Nat.mul_div_cancel_left q hM, h2lt q hqh]
        simp
      · have hq_ge : h₂ ≤ q := Nat.le_of_not_lt hqh
        rcases eq_or_lt_of_le hq_ge with rfl | hq_gt
        · have hk1 : kk.1 < h₁ := by
            have hMeq : M * h₂ = (h₁ + 1) * h₂ := rfl
            rw [hq, hMeq] at hkk_eq
            omega
          rw [hq, Nat.mul_div_cancel_left h₂ hM, h2eq]
          exact h1lt kk.1 hk1
        · exfalso
          have h1le : M * (h₂ + 1) ≤ M * q := Nat.mul_le_mul_left M hq_gt
          have hmul : M * (h₂ + 1) = M * h₂ + M := Nat.mul_succ M h₂
          dsimp [M] at h1le hmul hq
          nlinarith
    · simp
  · rw [hcoeff (M * h₂ + h₁)]
    rw [← Finset.sum_subset (s₁ := {(h₁, M * h₂)}) (Finset.singleton_subset_iff.mpr
      (mem_antidiagonal.mpr (by omega)))]
    · rw [Finset.sum_singleton, polyFamilyStretch_coeff, if_pos (dvd_mul_right M h₂),
        Nat.mul_div_cancel_left h₂ hM, h2eq]
      exact h1eq
    · intro kk hkk hne
      have hkk_eq := mem_antidiagonal.mp hkk
      rw [Finset.mem_singleton] at hne
      rw [polyFamilyStretch_coeff]
      split_ifs with hdiv
      · obtain ⟨q, hq⟩ := hdiv
        by_cases hqh : q < h₂
        · rw [hq, Nat.mul_div_cancel_left q hM, h2lt q hqh]
          simp
        · have hq_ge : h₂ ≤ q := Nat.le_of_not_lt hqh
          rcases eq_or_lt_of_le hq_ge with rfl | hq_gt
          · have hk1 : kk.1 < h₁ := by
              by_contra hge
              have : kk = (h₁, M * h₂) := Prod.ext (by omega) hq
              exact hne this
            rw [hq, Nat.mul_div_cancel_left h₂ hM, h2eq]
            exact h1lt kk.1 hk1
          · exfalso
            have h1le : M * (h₂ + 1) ≤ M * q := Nat.mul_le_mul_left M hq_gt
            have hmul : M * (h₂ + 1) = M * h₂ + M := Nat.mul_succ M h₂
            dsimp [M] at h1le hmul hq hkk_eq
            nlinarith
      · simp

lemma degenerates_trans {K : Type u} [Field K] {d : ℕ} {X Y Z : TensorObj K d}
    (hXY : Degenerates X Y) (hYZ : Degenerates Y Z) : Degenerates X Z := by
  obtain ⟨h₁, h1⟩ := hXY
  obtain ⟨h₂, h2⟩ := hYZ
  exact ⟨_, degeneratesOfOrder_trans h1 h2⟩

lemma degeneratesOfOrder_kron {K : Type u} [Field K] {d : ℕ}
    {X₁ Y₁ X₂ Y₂ : TensorObj K d} {h₁ h₂ : ℕ}
    (hX₁ : DegeneratesOfOrder X₁ Y₁ h₁) (hX₂ : DegeneratesOfOrder X₂ Y₂ h₂) :
    DegeneratesOfOrder (X₁.kron X₂) (Y₁.kron Y₂) (h₁ + h₂) := by
  obtain ⟨Φ₁, h1lt, h1eq⟩ := hX₁
  obtain ⟨Φ₂, h2lt, h2eq⟩ := hX₂
  let tmulHom (i : Fin d) : (Y₁.V i →ₗ[K] X₁.V i) →+ (Y₂.V i →ₗ[K] X₂.V i) →+
      (Y₁.V i ⊗[K] Y₂.V i →ₗ[K] X₁.V i ⊗[K] X₂.V i) :=
    { toFun := fun L₁ =>
        { toFun := fun L₂ => TensorProduct.map L₁ L₂
          map_zero' := TensorProduct.map_zero_right _
          map_add' := TensorProduct.map_add_right _ }
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp [TensorProduct.map_add_left] }
  let Φ : PolyFamily (X₁.kron X₂) (Y₁.kron Y₂) :=
    { A := fun i => finsuppConv (tmulHom i) (Φ₁.A i) (Φ₂.A i) }
  have hinter : ∀ (f₁ : ∀ i, Y₁.V i →ₗ[K] X₁.V i) (f₂ : ∀ i, Y₂.V i →ₗ[K] X₂.V i)
      (t₁ : PiTensorProduct K Y₁.V) (t₂ : PiTensorProduct K Y₂.V),
      PiTensorProduct.map (fun i => TensorProduct.map (f₁ i) (f₂ i)) (interchange t₁ t₂) =
        interchange (PiTensorProduct.map f₁ t₁) (PiTensorProduct.map f₂ t₂) := by
    intro f₁ f₂ t₁ t₂
    induction t₁ using PiTensorProduct.induction_on with
    | smul_tprod c₁ v₁ =>
      induction t₂ using PiTensorProduct.induction_on with
      | smul_tprod c₂ v₂ =>
        have h1 : interchange (tprod K v₁) (tprod K v₂) = tprod K fun i => v₁ i ⊗ₜ[K] v₂ i := by
          simp [interchange, interchangeOuter, interchangeInner]
        have h2 : interchange (tprod K fun i => (f₁ i) (v₁ i)) (tprod K fun i => (f₂ i) (v₂ i)) =
            tprod K fun i => (f₁ i) (v₁ i) ⊗ₜ[K] (f₂ i) (v₂ i) := by
          simp [interchange, interchangeOuter, interchangeInner]
        simp only [map_smul, LinearMap.smul_apply, h1, PiTensorProduct.map_tprod, h2,
          TensorProduct.map_tmul]
      | add x y ihx ihy =>
        simp only [map_add, ihx, ihy]
    | add x y ihx ihy =>
      simp only [map_add, LinearMap.add_apply, ihx, ihy]
  have hcoeff : ∀ k : ℕ, Φ.coeff k =
      ∑ kk ∈ antidiagonal k, interchange (Φ₁.coeff kk.1) (Φ₂.coeff kk.2) := by
    intro k
    change (∑ j ∈ Finset.Nat.antidiagonalTuple d k,
        (PiTensorProduct.map fun i => (finsuppConv (tmulHom i) (Φ₁.A i) (Φ₂.A i)) (j i))
          (interchange Y₁.t Y₂.t)) =
      ∑ kk ∈ antidiagonal k, interchange (Φ₁.coeff kk.1) (Φ₂.coeff kk.2)
    have h1 : ∀ j ∈ Finset.Nat.antidiagonalTuple d k,
        PiTensorProduct.map (fun i => finsuppConv (tmulHom i) (Φ₁.A i) (Φ₂.A i) (j i))
          (interchange Y₁.t Y₂.t) =
        ∑ ab : (i : Fin d) → {x : ℕ × ℕ // x ∈ antidiagonal (j i)},
          interchange (PiTensorProduct.map (fun i => Φ₁.A i (ab i).1.1) Y₁.t)
            (PiTensorProduct.map (fun i => Φ₂.A i (ab i).1.2) Y₂.t) := by
      intro j _
      have hsum : (fun i => finsuppConv (tmulHom i) (Φ₁.A i) (Φ₂.A i) (j i)) =
          fun i => ∑ ab : {x : ℕ × ℕ // x ∈ antidiagonal (j i)},
            TensorProduct.map (Φ₁.A i ab.1.1) (Φ₂.A i ab.1.2) := by
        ext i x
        rw [finsuppConv_apply, ← Finset.sum_attach (antidiagonal (j i))]
        simp [tmulHom]
      rw [hsum, piTensorProduct_map_sum]
      refine Finset.sum_congr rfl fun ab _ => hinter _ _ _ _
    rw [Finset.sum_congr rfl h1]
    have hsplit := sum_antidiagonalTuple_pi_antidiagonal d k (fun u v =>
      interchange (PiTensorProduct.map (fun i => Φ₁.A i (u i)) Y₁.t)
        (PiTensorProduct.map (fun i => Φ₂.A i (v i)) Y₂.t))
    rw [hsplit]
    refine Finset.sum_congr rfl fun kk _ => ?_
    dsimp [PolyFamily.coeff]
    rw [map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    symm
    rw [map_sum, LinearMap.sum_apply]
  refine ⟨Φ, fun k hk => ?_, ?_⟩
  · rw [hcoeff k]
    refine Finset.sum_eq_zero fun kk hkk => ?_
    have hkk_eq := mem_antidiagonal.mp hkk
    by_cases hk1 : kk.1 < h₁
    · rw [h1lt kk.1 hk1, map_zero, LinearMap.zero_apply]; rfl
    · have hk2 : kk.2 < h₂ := by omega
      rw [h2lt kk.2 hk2, map_zero]; rfl
  · rw [hcoeff (h₁ + h₂)]
    rw [← Finset.sum_subset (s₁ := {(h₁, h₂)}) (Finset.singleton_subset_iff.mpr
      (mem_antidiagonal.mpr rfl))]
    · rw [Finset.sum_singleton, h1eq, h2eq]; rfl
    · intro kk hkk hne
      have hkk_eq := mem_antidiagonal.mp hkk
      rw [Finset.mem_singleton] at hne
      by_cases hk1 : kk.1 < h₁
      · rw [h1lt kk.1 hk1, map_zero, LinearMap.zero_apply]
      · have hk2 : kk.2 < h₂ := by
          by_contra hge
          exact hne (Prod.ext (by omega) (by omega))
        rw [h2lt kk.2 hk2, map_zero]

lemma degeneratesOfOrder_kronPow {K : Type u} [Field K] {d : ℕ}
    {X Y : TensorObj K d} {h : ℕ} (hXY : DegeneratesOfOrder X Y h) (N : ℕ) :
    DegeneratesOfOrder (X.kronPow N) (Y.kronPow N) (h * N) := by
  induction N with
  | zero =>
    rw [Nat.mul_zero]
    exact degenerates_of_restrict ⟨fun _ => LinearMap.id, by
      show PiTensorProduct.map (fun _ => LinearMap.id) TensorObj.oneObj.t = TensorObj.oneObj.t
      rw [PiTensorProduct.map_id]; rfl⟩
  | succ n ih =>
    rw [TensorObj.kronPow, TensorObj.kronPow, Nat.mul_succ]
    exact (add_comm h (h * n)) ▸ degeneratesOfOrder_kron hXY ih

lemma degeneratesOfOrder_le_choose_mul {K : Type u} [Field K] {d : ℕ} (hd : 1 ≤ d)
    {X Y : TensorObj K d} {b : ℕ} (hXY : DegeneratesOfOrder X Y b) :
    TensorObj.Restrict X ((TensorObj.diagObj K d ((b + d - 1).choose (d - 1))).kron Y) := by
  obtain ⟨Φ, _, hbeq⟩ := hXY
  set q := (b + d - 1).choose (d - 1)
  have hcard : (Finset.Nat.antidiagonalTuple d b).card = q := card_antidiagonalTuple d b hd
  let xEquiv : Fin q ≃ {x : Fin d → ℕ // x ∈ Finset.Nat.antidiagonalTuple d b} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  let f : ∀ i : Fin d, ((Fin q → K) ⊗[K] Y.V i) →ₗ[K] X.V i := fun i =>
    TensorProduct.lift
      { toFun := fun v => (∑ a : Fin q, v a • Φ.A i ((xEquiv a).1 i))
        map_add' := fun v₁ v₂ => by
          ext y
          simp [Finset.sum_add_distrib, add_smul]
        map_smul' := fun c v => by
          ext y
          simp [Finset.smul_sum, mul_smul] }
  refine ⟨f, ?_⟩
  have hf_single : ∀ (a : Fin q) (i : Fin d),
      (f i).comp (TensorProduct.mk K (Fin q → K) (Y.V i) (Pi.single a (1 : K))) =
        Φ.A i ((xEquiv a).1 i) := fun a i => by
    ext y
    simp [f, Pi.single_apply]
  have hdiag : (TensorObj.diagObj K d q).t =
      ∑ a : Fin q, tprod K (fun _ => (Pi.single a (1 : K) : Fin q → K)) := rfl
  have hinter_sum : ∀ (a : Fin q) (t : PiTensorProduct K Y.V),
      PiTensorProduct.map f (interchange (tprod K (fun _ => (Pi.single a (1 : K) : Fin q → K))) t) =
        PiTensorProduct.map (fun i => Φ.A i ((xEquiv a).1 i)) t := fun a t => by
    induction t using PiTensorProduct.induction_on with
    | smul_tprod c v =>
      have hinc : interchange (tprod K (fun _ : Fin d => (Pi.single a (1 : K) : Fin q → K)))
          (tprod K v) = tprod K (fun i => (Pi.single a (1 : K) : Fin q → K) ⊗ₜ[K] v i) := by
        simp [interchange, interchangeOuter, interchangeInner]
      rw [map_smul, map_smul, hinc, PiTensorProduct.map_tprod]
      symm
      rw [map_smul, PiTensorProduct.map_tprod]
      congr 1
      congr 1
      funext i
      exact (LinearMap.congr_fun (hf_single a i) (v i)).symm
    | add x y ihx ihy =>
      simp only [map_add, ihx, ihy]
  show PiTensorProduct.map f (interchange (TensorObj.diagObj K d q).t Y.t) = X.t
  have hsum_inter : interchange (∑ a : Fin q, tprod K (fun _ : Fin d => (Pi.single a (1 : K) : Fin q → K))) Y.t =
      ∑ a : Fin q, interchange (tprod K (fun _ : Fin d => (Pi.single a (1 : K) : Fin q → K))) Y.t := by
    rw [map_sum, LinearMap.sum_apply]
  change PiTensorProduct.map f (interchange
      (∑ a : Fin q, tprod K (fun _ : Fin d => (Pi.single a (1 : K) : Fin q → K))) Y.t) = X.t
  rw [hsum_inter, map_sum]
  simp_rw [hinter_sum]
  rw [← hbeq, PolyFamily.coeff, ← Finset.sum_attach (Finset.Nat.antidiagonalTuple d b)]
  exact Fintype.sum_equiv xEquiv _ _ fun _ => rfl

lemma degenerates_spec_le {K : Type u} [Field K] {d : ℕ} (hd : 1 < d)
    {X Y : TensorObj K d} (hXY : Degenerates X Y) (φ : Spec K d hd) :
    φ (TensorQ.toQ X) ≤ φ (TensorQ.toQ Y) := by
  obtain ⟨b, hb⟩ := hXY
  have h1 : 1 ≤ d := by omega
  have hle_N : ∀ N : ℕ, 1 ≤ N →
      (φ (TensorQ.toQ X)) ^ N ≤
        (((b * N + d - 1).choose (d - 1) : ℕ) : ℝ) * (φ (TensorQ.toQ Y)) ^ N := by
    intro N _
    have hpow := degeneratesOfOrder_le_choose_mul h1 (degeneratesOfOrder_kronPow hb N)
    set q := (b * N + d - 1).choose (d - 1)
    have hq_le : (TensorQ.tensorStrassen K d hd).le (TensorQ.toQ (X.kronPow N))
        ((q : TensorQ K d) * TensorQ.toQ (Y.kronPow N)) := by
      show TensorQ.le (TensorQ.toQ (X.kronPow N))
        (TensorQ.toQ ((TensorObj.diagObj K d q).kron (Y.kronPow N)))
      rw [TensorQ.le_toQ]
      exact hpow
    have hφ : φ (TensorQ.toQ (X.kronPow N)) ≤
        φ ((q : TensorQ K d) * TensorQ.toQ (Y.kronPow N)) := φ.monotone' hq_le
    rw [TensorQ.toQ_kronPow, TensorQ.toQ_kronPow, map_mul, map_pow, map_pow, map_natCast] at hφ
    exact hφ
  have hX_nn : 0 ≤ φ (TensorQ.toQ X) := MME.AsymptoticSpectrumPoint.nonneg φ _
  have hY_nn : 0 ≤ φ (TensorQ.toQ Y) := MME.AsymptoticSpectrumPoint.nonneg φ _
  have hchoose_le : ∀ N : ℕ, 1 ≤ N →
      ((b * N + d - 1).choose (d - 1) : ℝ) ≤ (b * (N : ℝ) + d) ^ (d - 1) := by
    intro N _
    have h1' : (b * N + d - 1).choose (d - 1) ≤ (b * N + d - 1) ^ (d - 1) := by
      have hfac := Nat.descFactorial_le_pow (b * N + d - 1) (d - 1)
      have hch := Nat.choose_eq_descFactorial_div_factorial (b * N + d - 1) (d - 1)
      calc (b * N + d - 1).choose (d - 1)
          = (b * N + d - 1).descFactorial (d - 1) / (d - 1).factorial := hch
        _ ≤ (b * N + d - 1).descFactorial (d - 1) := Nat.div_le_self _ _
        _ ≤ (b * N + d - 1) ^ (d - 1) := hfac
    have h2' : ((b * N + d - 1 : ℕ) : ℝ) ≤ b * (N : ℝ) + d := by
      have : b * N + d - 1 ≤ b * N + d := Nat.sub_le _ _
      exact_mod_cast this
    exact (Nat.cast_le.mpr h1').trans (by push_cast; gcongr)
  have hpow_rpow : ∀ N : ℕ, 1 ≤ N →
      φ (TensorQ.toQ X) ≤ ((b * (N : ℝ) + d) ^ ((1 : ℝ) / N)) ^ (d - 1) * φ (TensorQ.toQ Y) := by
    intro N hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have h1'' := (hle_N N hN).trans (mul_le_mul_of_nonneg_right (hchoose_le N hN) (pow_nonneg hY_nn N))
    have hr := Real.rpow_le_rpow (pow_nonneg hX_nn N) h1'' (by positivity : (0 : ℝ) ≤ 1 / N)
    rw [← Real.rpow_natCast (φ (TensorQ.toQ X)) N, ← Real.rpow_mul hX_nn,
      mul_one_div_cancel hNpos.ne', Real.rpow_one] at hr
    rw [Real.mul_rpow (by positivity) (pow_nonneg hY_nn N),
      ← Real.rpow_natCast (φ (TensorQ.toQ Y)) N, ← Real.rpow_mul hY_nn,
      mul_one_div_cancel hNpos.ne', Real.rpow_one] at hr
    rw [← Real.rpow_natCast (b * (N : ℝ) + d) (d - 1), ← Real.rpow_mul (by positivity),
      mul_comm ((d - 1 : ℕ) : ℝ) ((1 : ℝ) / N), Real.rpow_mul (by positivity),
      Real.rpow_natCast] at hr
    exact hr
  have hlim : Tendsto (fun N : ℕ => ((b * (N : ℝ) + d) ^ ((1 : ℝ) / N)) ^ (d - 1) * φ (TensorQ.toQ Y))
      atTop (nhds (1 ^ (d - 1) * φ (TensorQ.toQ Y))) := by
    have hbase : Tendsto (fun N : ℕ => (b * (N : ℝ) + d) ^ ((1 : ℝ) / N)) atTop (nhds 1) := by
      have hle1 : ∀ᶠ N : ℕ in atTop, 1 ≤ (b * (N : ℝ) + d) ^ ((1 : ℝ) / N) := by
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hbd : (1 : ℝ) ≤ b * (N : ℝ) + d := by
          have : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
          linarith [show (0 : ℝ) ≤ b * (N : ℝ) by positivity]
        exact Real.one_le_rpow hbd (by positivity)
      have hle2 : ∀ᶠ N : ℕ in atTop,
          (b * (N : ℝ) + d) ^ ((1 : ℝ) / N) ≤ ((b + d : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / N) := by
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
        have hbd : b * (N : ℝ) + d ≤ (b + d : ℝ) * (N : ℝ) := by nlinarith
        exact Real.rpow_le_rpow (by positivity) hbd (by positivity)
      have hlim_top : Tendsto (fun N : ℕ => ((b + d : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / N)) atTop (nhds 1) := by
        have hprod : (fun N : ℕ => ((b + d : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / N)) =ᶠ[atTop]
            fun N => (b + d : ℝ) ^ ((1 : ℝ) / N) * (N : ℝ) ^ ((1 : ℝ) / N) := by
          filter_upwards [eventually_ge_atTop 1] with N hN
          rw [Real.mul_rpow (by positivity) (by positivity)]
        refine Tendsto.congr' hprod.symm ?_
        have h1' : Tendsto (fun N : ℕ => (b + d : ℝ) ^ ((1 : ℝ) / N)) atTop (nhds ((b + d : ℝ) ^ (0 : ℝ))) :=
          Tendsto.rpow tendsto_const_nhds
            (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop) (Or.inl (by
              have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
              positivity))
        rw [Real.rpow_zero] at h1'
        have h2' : Tendsto (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / N)) atTop (nhds 1) :=
          (tendsto_rpow_div.comp tendsto_natCast_atTop_atTop).congr (fun N => by simp [one_div])
        simpa using h1'.mul h2'
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_top hle1 hle2
    exact ((hbase.pow (d - 1)).mul tendsto_const_nhds)
  rw [one_pow, one_mul] at hlim
  exact ge_of_tendsto hlim (by filter_upwards [eventually_ge_atTop 1] with N hN; exact hpow_rpow N hN)

lemma degenerates_asymptoticRank_le {K : Type u} [Field K] {d : ℕ} (hd : 1 < d)
    {X Y : TensorObj K d} (hXY : Degenerates X Y) :
    tensorAsymptoticRank X ≤ tensorAsymptoticRank Y := by
  rw [TensorQ.tensorAsymptoticRank_eq hd X, TensorQ.tensorAsymptoticRank_eq hd Y]
  rw [mme_strassen_duality, mme_strassen_duality]
  refine ciSup_le fun φ => ?_
  exact (degenerates_spec_le hd hXY φ).trans
    (le_ciSup (MME.StrassenPreorder.spectrum_eval_bddAbove (TensorQ.tensorStrassen K d hd) _) φ)


/-! ### Part 2: `flatteningRank_kron`, `flatteningRank_polyMulTensor`, and `lemma_3_2` -/

noncomputable def interchangeLinearEquiv {K : Type u} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V W : ι → Type u) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Module.Finite K (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)] [∀ i, Module.Finite K (W i)] :
    (PiTensorProduct K V ⊗[K] PiTensorProduct K W) ≃ₗ[K]
      PiTensorProduct K (fun i => V i ⊗[K] W i) := by
  let bV := fun i => Module.Free.chooseBasis K (V i)
  let bW := fun i => Module.Free.chooseBasis K (W i)
  let bL := (Basis.piTensorProduct bV).tensorProduct (Basis.piTensorProduct bW)
  let bR := Basis.piTensorProduct (fun i => (bV i).tensorProduct (bW i))
  let eIdx : ((i : ι) → Module.Free.ChooseBasisIndex K (V i)) ×
      ((i : ι) → Module.Free.ChooseBasisIndex K (W i)) ≃
      ((i : ι) → Module.Free.ChooseBasisIndex K (V i) × Module.Free.ChooseBasisIndex K (W i)) :=
    { toFun := fun p i => (p.1 i, p.2 i)
      invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  refine LinearEquiv.ofLinearMap
    (TensorProduct.lift (interchange : PiTensorProduct K V →ₗ[K] PiTensorProduct K W →ₗ[K] _))
    (bR.constr K fun f => bL (eIdx.symm f)) ?_ ?_
  · apply bR.ext
    intro f
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Module.Basis.constr_basis]
    have hbL : bL (eIdx.symm f) =
        (Basis.piTensorProduct bV (fun i => (f i).1)) ⊗ₜ[K]
          (Basis.piTensorProduct bW (fun i => (f i).2)) := by
      dsimp only [bL]; rw [Module.Basis.tensorProduct_apply]; rfl
    rw [hbL, TensorProduct.lift.tmul]
    have h1 : Basis.piTensorProduct bV (fun i => (f i).1) = tprod K fun i => bV i (f i).1 := by
      rw [Basis.piTensorProduct_apply]
    have h2 : Basis.piTensorProduct bW (fun i => (f i).2) = tprod K fun i => bW i (f i).2 := by
      rw [Basis.piTensorProduct_apply]
    rw [h1, h2]
    have hinc : interchange (tprod K fun i => bV i (f i).1) (tprod K fun i => bW i (f i).2) =
        tprod K fun i => bV i (f i).1 ⊗ₜ[K] bW i (f i).2 := by
      simp [interchange, interchangeOuter, interchangeInner]
    rw [hinc]
    dsimp only [bR]
    rw [Basis.piTensorProduct_apply]
    congr 1; funext i; exact (Module.Basis.tensorProduct_apply (bV i) (bW i) (f i).1 (f i).2).symm
  · apply bL.ext
    intro ⟨f₁, f₂⟩
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    have hbL : bL (f₁, f₂) =
        (Basis.piTensorProduct bV f₁) ⊗ₜ[K] (Basis.piTensorProduct bW f₂) := by
      dsimp only [bL]; rw [Module.Basis.tensorProduct_apply]
    have h1 : Basis.piTensorProduct bV f₁ = tprod K fun i => bV i (f₁ i) := by
      rw [Basis.piTensorProduct_apply]
    have h2 : Basis.piTensorProduct bW f₂ = tprod K fun i => bW i (f₂ i) := by
      rw [Basis.piTensorProduct_apply]
    have hinc : interchange (tprod K fun i => bV i (f₁ i)) (tprod K fun i => bW i (f₂ i)) =
        bR (eIdx (f₁, f₂)) := by
      dsimp only [bR]
      rw [Basis.piTensorProduct_apply]
      simp [interchange, interchangeOuter, interchangeInner, eIdx, Module.Basis.tensorProduct_apply]
    conv_lhs =>
      rw [hbL, TensorProduct.lift.tmul, h1, h2, hinc, Module.Basis.constr_basis,
        Equiv.symm_apply_apply]

lemma finrank_range_tensorProduct_map {K : Type u} [Field K]
    {U₁ V₁ U₂ V₂ : Type u}
    [AddCommGroup U₁] [Module K U₁] [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup U₂] [Module K U₂] [AddCommGroup V₂] [Module K V₂]
    [Module.Finite K V₁] [Module.Finite K V₂]
    (T₁ : U₁ →ₗ[K] V₁) (T₂ : U₂ →ₗ[K] V₂) :
    Module.finrank K (LinearMap.range (TensorProduct.map T₁ T₂)) =
      Module.finrank K (LinearMap.range T₁) * Module.finrank K (LinearMap.range T₂) := by
  have hdecomp : TensorProduct.map T₁ T₂ =
      (TensorProduct.map (LinearMap.range T₁).subtype (LinearMap.range T₂).subtype).comp
        (TensorProduct.map T₁.rangeRestrict T₂.rangeRestrict) := by
    rw [← TensorProduct.map_comp]
    congr 1
  rw [hdecomp]
  have hsurj : Function.Surjective (TensorProduct.map T₁.rangeRestrict T₂.rangeRestrict) :=
    TensorProduct.map_surjective T₁.surjective_rangeRestrict T₂.surjective_rangeRestrict
  have hrange : LinearMap.range
      ((TensorProduct.map (LinearMap.range T₁).subtype (LinearMap.range T₂).subtype).comp
        (TensorProduct.map T₁.rangeRestrict T₂.rangeRestrict)) =
      LinearMap.range (TensorProduct.map (LinearMap.range T₁).subtype (LinearMap.range T₂).subtype) :=
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj)
  rw [hrange]
  obtain ⟨r₁, hr₁⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.range T₁).subtype
    (LinearMap.ker_eq_bot.mpr Subtype.coe_injective)
  obtain ⟨r₂, hr₂⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.range T₂).subtype
    (LinearMap.ker_eq_bot.mpr Subtype.coe_injective)
  have hinj : Function.Injective (TensorProduct.map (LinearMap.range T₁).subtype (LinearMap.range T₂).subtype) := by
    refine Function.HasLeftInverse.injective ⟨TensorProduct.map r₁ r₂, fun x => ?_⟩
    change ((TensorProduct.map r₁ r₂).comp
      (TensorProduct.map (LinearMap.range T₁).subtype (LinearMap.range T₂).subtype)) x = x
    rw [← TensorProduct.map_comp, hr₁, hr₂, TensorProduct.map_id, LinearMap.id_apply]
  have heq_range := LinearEquiv.ofInjective _ hinj
  rw [← heq_range.finrank_eq]
  exact Module.finrank_tensorProduct

lemma flatteningRank_kron {K : Type u} [Field K] {d : ℕ}
    (σ : Split (Fin d)) (X Y : TensorObj K d) :
    flatteningRank σ (TensorObj.kron X Y) = flatteningRank σ X * flatteningRank σ Y := by
  let A₁ := PiTensorProduct K (fun i : σ.S => X.V i)
  let A₂ := PiTensorProduct K (fun i : σ.S => Y.V i)
  let B₁ := PiTensorProduct K (fun i : Sc σ => X.V i)
  let B₂ := PiTensorProduct K (fun i : Sc σ => Y.V i)
  have : Module.Finite K A₁ := Module.Finite.of_basis (Basis.piTensorProduct fun i => Module.Free.chooseBasis K (X.V i))
  have : Module.Finite K A₂ := Module.Finite.of_basis (Basis.piTensorProduct fun i => Module.Free.chooseBasis K (Y.V i))
  have : Module.Finite K B₁ := Module.Finite.of_basis (Basis.piTensorProduct fun i => Module.Free.chooseBasis K (X.V i))
  have : Module.Finite K B₂ := Module.Finite.of_basis (Basis.piTensorProduct fun i => Module.Free.chooseBasis K (Y.V i))
  let eS := interchangeLinearEquiv (K := K) (fun i : σ.S => X.V i) (fun i : σ.S => Y.V i)
  let eSc := interchangeLinearEquiv (K := K) (fun i : Sc σ => X.V i) (fun i : Sc σ => Y.V i)
  let eDual : (Module.Dual K A₁ ⊗[K] Module.Dual K A₂) ≃ₗ[K]
      Module.Dual K (PiTensorProduct K (fun i : σ.S => X.V i ⊗[K] Y.V i)) :=
    (TensorProduct.dualDistribEquiv K A₁ A₂).trans eS.symm.dualMap
  have hsplit : ∀ (t₁ : PiTensorProduct K X.V) (t₂ : PiTensorProduct K Y.V),
      splitTensorEquiv σ (interchange t₁ t₂) =
        TensorProduct.map eS.toLinearMap eSc.toLinearMap
          (TensorProduct.tensorTensorTensorComm K A₁ B₁ A₂ B₂
            ((splitTensorEquiv σ t₁) ⊗ₜ[K] (splitTensorEquiv σ t₂))) := by
    intro t₁ t₂
    induction t₁ using PiTensorProduct.induction_on with
    | smul_tprod c₁ v₁ =>
      induction t₂ using PiTensorProduct.induction_on with
      | smul_tprod c₂ v₂ =>
        have hinc : interchange (c₁ • tprod K v₁) (c₂ • tprod K v₂) =
            c₁ • c₂ • tprod K (fun i => v₁ i ⊗ₜ[K] v₂ i) := by
          simp only [interchange, interchangeOuter, interchangeInner, map_smul, LinearMap.smul_apply]
          simp [smul_comm c₂ c₁]
        rw [hinc, map_smul, map_smul, splitTensorEquiv_tprod]
        rw [map_smul, map_smul, splitTensorEquiv_tprod, splitTensorEquiv_tprod]
        simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul, smul_smul]
        rw [mul_comm c₁ c₂]
        congr 1
        have hcomm_t : TensorProduct.tensorTensorTensorComm K A₁ B₁ A₂ B₂
            ((tprod K (fun i : σ.S => v₁ i) ⊗ₜ[K] tprod K (fun i : Sc σ => v₁ i)) ⊗ₜ[K]
             (tprod K (fun i : σ.S => v₂ i) ⊗ₜ[K] tprod K (fun i : Sc σ => v₂ i))) =
            (tprod K (fun i : σ.S => v₁ i) ⊗ₜ[K] tprod K (fun i : σ.S => v₂ i)) ⊗ₜ[K]
            (tprod K (fun i : Sc σ => v₁ i) ⊗ₜ[K] tprod K (fun i : Sc σ => v₂ i)) :=
          TensorProduct.tensorTensorTensorComm_tmul _ _ _ _ _
        rw [hcomm_t, TensorProduct.map_tmul]
        congr 1
        · change _ = eS (tprod K (fun i : σ.S => v₁ i) ⊗ₜ[K] tprod K (fun i : σ.S => v₂ i))
          simp [eS, interchangeLinearEquiv, interchange, interchangeOuter, interchangeInner]
        · change _ = eSc (tprod K (fun i : Sc σ => v₁ i) ⊗ₜ[K] tprod K (fun i : Sc σ => v₂ i))
          simp [eSc, interchangeLinearEquiv, interchange, interchangeOuter, interchangeInner]
      | add y₁ y₂ ihy₁ ihy₂ =>
        simp only [map_add, TensorProduct.tmul_add, ihy₁, ihy₂]
    | add x₁ x₂ ihx₁ ihx₂ =>
      simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, ihx₁, ihx₂]
  have hcomm : ∀ (z₁ : A₁ ⊗[K] B₁) (z₂ : A₂ ⊗[K] B₂),
      (tensorToDualHom K _ _
        (TensorProduct.map eS.toLinearMap eSc.toLinearMap
          (TensorProduct.tensorTensorTensorComm K A₁ B₁ A₂ B₂ (z₁ ⊗ₜ[K] z₂)))).comp
          eDual.toLinearMap =
      eSc.toLinearMap.comp (TensorProduct.map (tensorToDualHom K A₁ B₁ z₁) (tensorToDualHom K A₂ B₂ z₂)) := by
    intro z₁ z₂
    induction z₁ using TensorProduct.induction_on with
    | zero => simp
    | add u₁ u₂ ih₁ ih₂ =>
      simp only [TensorProduct.add_tmul, map_add, LinearMap.add_comp, ih₁, ih₂,
        TensorProduct.map_add_left, LinearMap.comp_add]
    | tmul a₁ b₁ =>
      induction z₂ using TensorProduct.induction_on with
      | zero => simp
      | add v₁ v₂ ih₁ ih₂ =>
        simp only [TensorProduct.tmul_add, map_add, LinearMap.add_comp, ih₁, ih₂,
          TensorProduct.map_add_right, LinearMap.comp_add]
      | tmul a₂ b₂ =>
        apply TensorProduct.ext'
        intro f₁ f₂
        have hcomm_t : TensorProduct.tensorTensorTensorComm K A₁ B₁ A₂ B₂
            ((a₁ ⊗ₜ[K] b₁) ⊗ₜ[K] (a₂ ⊗ₜ[K] b₂)) = (a₁ ⊗ₜ[K] a₂) ⊗ₜ[K] (b₁ ⊗ₜ[K] b₂) :=
          TensorProduct.tensorTensorTensorComm_tmul _ _ _ _ _
        simp only [hcomm_t, TensorProduct.map_tmul, LinearMap.comp_apply, tensorToDualHom_tmul]
        have heval : eDual (f₁ ⊗ₜ[K] f₂) (eS (a₁ ⊗ₜ[K] a₂)) = f₁ a₁ * f₂ a₂ := by
          simp [eDual, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply,
            TensorProduct.dualDistribEquiv]
        change (eDual (f₁ ⊗ₜ[K] f₂)) (eS (a₁ ⊗ₜ[K] a₂)) • eSc (b₁ ⊗ₜ[K] b₂) =
          eSc ((f₁ a₁ • b₁) ⊗ₜ[K] (f₂ a₂ • b₂))
        rw [heval]
        simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul, smul_smul,
          mul_comm (f₁ a₁) (f₂ a₂)]
  have hmap : flatteningMap σ (TensorObj.kron X Y) =
      (eSc.toLinearMap.comp (TensorProduct.map (flatteningMap σ X) (flatteningMap σ Y))).comp
        eDual.symm.toLinearMap := by
    unfold flatteningMap
    have h1 := hcomm (splitTensorEquiv σ X.t) (splitTensorEquiv σ Y.t)
    have hsp := hsplit X.t Y.t
    change (tensorToDualHom K _ _ (splitTensorEquiv σ (interchange X.t Y.t))) = _
    rw [hsp, ← h1]
    ext g
    simp
  unfold flatteningRank
  change Module.finrank K ↥(LinearMap.range (flatteningMap σ (TensorObj.kron X Y))) = _
  rw [hmap]
  have hrange : LinearMap.range
      ((eSc.toLinearMap.comp (TensorProduct.map (flatteningMap σ X) (flatteningMap σ Y))).comp
        eDual.symm.toLinearMap) =
      Submodule.map eSc.toLinearMap
        (LinearMap.range (TensorProduct.map (flatteningMap σ X) (flatteningMap σ Y))) := by
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr eDual.symm.surjective)]
    rw [LinearMap.range_comp]
  change Module.finrank K ↥(LinearMap.range
      ((eSc.toLinearMap.comp (TensorProduct.map (flatteningMap σ X) (flatteningMap σ Y))).comp
        eDual.symm.toLinearMap)) = _
  rw [hrange]
  have hinj_eSc : Function.Injective eSc.toLinearMap := eSc.injective
  rw [← (Submodule.equivMapOfInjective eSc.toLinearMap hinj_eSc
    (LinearMap.range (TensorProduct.map (flatteningMap σ X) (flatteningMap σ Y)))).finrank_eq]
  exact finrank_range_tensorProduct_map (flatteningMap σ X) (flatteningMap σ Y)

/-! ### Part 3: `lemma_3_2` -/

private def tupleOfSum : ∀ (m : ℕ) (a : Fin m → ℕ) (_ha : ∀ j, 0 < a j) (s : ℕ),
    s ≤ ∑ j : Fin m, (a j - 1) → ((j : Fin m) → Fin (a j))
  | 0, _, _, _, _ => fun j => Fin.elim0 j
  | m + 1, a, ha, s, hs =>
    let cap := a 0 - 1
    let first := min s cap
    let rest := s - first
    have hsum : ∑ j : Fin (m + 1), (a j - 1) = cap + ∑ j : Fin m, (a j.succ - 1) :=
      Fin.sum_univ_succ _
    have hrest : rest ≤ ∑ j : Fin m, (a j.succ - 1) := by omega
    Fin.cons ⟨first, by have := ha 0; omega⟩
      (tupleOfSum m (fun j => a j.succ) (fun j => ha j.succ) rest hrest)

private lemma sum_tupleOfSum : ∀ (m : ℕ) (a : Fin m → ℕ) (ha : ∀ j, 0 < a j) (s : ℕ)
    (hs : s ≤ ∑ j : Fin m, (a j - 1)),
    ∑ j : Fin m, (tupleOfSum m a ha s hs j : ℕ) = s
  | 0, _, _, s, hs => by simp at hs; exact hs.symm
  | m + 1, a, ha, s, hs => by
    rw [Fin.sum_univ_succ]
    dsimp [tupleOfSum]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [sum_tupleOfSum]
    have hsum : ∑ j : Fin (m + 1), (a j - 1) = (a 0 - 1) + ∑ j : Fin m, (a j.succ - 1) :=
      Fin.sum_univ_succ _
    omega

private lemma flatteningRank_polyMulTensor {K : Type u} [Field K] {n : ℕ} (hn : 1 < n)
    (a : Fin (n - 1) → ℕ) (ha : ∀ j, 0 < a j) :
    let σ : Split (Fin n) :=
      { S := Finset.univ.filter fun d : Fin n => d.1 < n - 1
        hS := ⟨⟨0, by omega⟩, by simp; omega⟩
        hSc := ⟨⟨n - 1, by omega⟩, by simp; omega⟩ }
    flatteningRank σ (polyMulTensor K n a) = 1 + ∑ j, (a j - 1) := by
  intro σ
  set D := 1 + ∑ j, (a j - 1)
  let dLast : Fin n := ⟨n - 1, by omega⟩
  have hdLast_Sc : dLast ∈ Sc σ := by
    simp only [Sc, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, σ, dLast]
    omega
  have hd_eq : ∀ i : Sc σ, i.1 = dLast := fun i => by
    have hmem := i.2
    simp only [Sc, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, σ] at hmem
    ext; dsimp [dLast]; omega
  let bS : Module.Basis ((i : σ.S) → Fin (polyDims a i.1)) K
      (PiTensorProduct K (fun i : σ.S => Fin (polyDims a i.1) → K)) :=
    Basis.piTensorProduct (fun i => Pi.basisFun K (Fin (polyDims a i.1)))
  let bSc : Module.Basis ((i : Sc σ) → Fin (polyDims a i.1)) K
      (PiTensorProduct K (fun i : Sc σ => Fin (polyDims a i.1) → K)) :=
    Basis.piTensorProduct (fun i => Pi.basisFun K (Fin (polyDims a i.1)))
  have hSc_card : Fintype.card ((i : Sc σ) → Fin (polyDims a i.1)) = D := by
    let e : ((i : Sc σ) → Fin (polyDims a i.1)) ≃ Fin D :=
      { toFun := fun f =>
          Fin.cast (by
            have hlt : ¬ dLast.1 < n - 1 := Nat.lt_irrefl _
            simp [polyDims, hlt, D]) (f ⟨dLast, hdLast_Sc⟩)
        invFun := fun s i =>
          Fin.cast (by
            have he := hd_eq i
            have hlt : ¬ i.1.1 < n - 1 := by rw [he]; exact Nat.lt_irrefl _
            simp [polyDims, hlt, D]) s
        left_inv := fun f => by
          ext i
          have he := hd_eq i
          have : i = ⟨dLast, hdLast_Sc⟩ := Subtype.ext he
          cases this; simp
        right_inv := fun s => by simp }
    exact (Fintype.card_congr e).trans (Fintype.card_fin D)
  have hle_D : flatteningRank σ (polyMulTensor K n a) ≤ D := by
    unfold flatteningRank
    refine (Submodule.finrank_le _).trans ?_
    change Module.finrank K (PiTensorProduct K (fun i : Sc σ => Fin (polyDims a i.1) → K)) ≤ D
    rw [Module.finrank_eq_card_basis bSc, hSc_card]
  have hs_le : ∀ s : Fin D, s.1 ≤ ∑ j : Fin (n - 1), (a j - 1) := fun s => by
    have := s.2; dsimp [D] at this; omega
  let rowIdx : Fin D → ((i : σ.S) → Fin (polyDims a i.1)) := fun s i =>
    have hi : i.1.1 < n - 1 := (Finset.mem_filter.mp i.2).2
    Fin.cast (by simp [polyDims, hi]) (tupleOfSum (n - 1) a ha s.1 (hs_le s) ⟨i.1.1, hi⟩)
  let colIdx : Fin D → ((i : Sc σ) → Fin (polyDims a i.1)) := fun t i =>
    have he := hd_eq i
    have hlt : ¬ i.1.1 < n - 1 := by rw [he]; exact Nat.lt_irrefl _
    Fin.cast (by simp [polyDims, hlt, D]) t
  let tPoly : PiTensorProduct K (fun d : Fin n => Fin (polyDims a d) → K) :=
    ∑ idx : ((j : Fin (n - 1)) → Fin (a j)),
      PiTensorProduct.tprod K (fun d => (Pi.single (polyIdx a idx d) (1 : K) : Fin (polyDims a d) → K))
  have hsplit_poly : splitTensorEquiv σ tPoly =
      ∑ idx : ((j : Fin (n - 1)) → Fin (a j)),
        (bS (fun i => polyIdx a idx i.1)) ⊗ₜ[K] (bSc (fun i => polyIdx a idx i.1)) := by
    let spl : PiTensorProduct K (fun d : Fin n => Fin (polyDims a d) → K) →ₗ[K]
        (PiTensorProduct K (fun i : σ.S => Fin (polyDims a i.1) → K) ⊗[K]
         PiTensorProduct K (fun i : Sc σ => Fin (polyDims a i.1) → K)) :=
      (splitTensorEquiv σ).toLinearMap
    change spl tPoly = _
    dsimp only [tPoly, spl]
    rw [map_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    change splitTensorEquiv σ (PiTensorProduct.tprod K _) = _
    rw [splitTensorEquiv_tprod]
    congr 1
    · dsimp only [bS]; rw [Basis.piTensorProduct_apply]; congr 1; funext i; exact (Pi.basisFun_apply K _ _).symm
    · dsimp only [bSc]; rw [Basis.piTensorProduct_apply]; congr 1; funext i; exact (Pi.basisFun_apply K _ _).symm
  have hf_eval : ∀ s : Fin D,
      tensorToDualHom K _ _ (splitTensorEquiv σ tPoly) (bS.dualBasis (rowIdx s)) =
        bSc (colIdx s) := by
    intro s
    rw [hsplit_poly, map_sum, LinearMap.sum_apply]
    simp_rw [tensorToDualHom_tmul, Module.Basis.dualBasis_apply_self]
    let idx0 : (j : Fin (n - 1)) → Fin (a j) := tupleOfSum (n - 1) a ha s.1 (hs_le s)
    have heq_idx0 : ∀ idx, (fun i : σ.S => polyIdx a idx i.1) = rowIdx s ↔ idx = idx0 := by
      intro idx
      constructor
      · intro h
        funext j
        have hjS : (⟨j.1, by omega⟩ : Fin n) ∈ σ.S := by simp [σ, j.2]
        have hval := congrArg Fin.val (congrFun h ⟨⟨j.1, by omega⟩, hjS⟩)
        change (if h : j.1 < n - 1 then (idx ⟨j.1, h⟩ : ℕ) else _) = _ at hval
        rw [dif_pos j.2] at hval
        exact Fin.ext hval
      · intro h
        subst h
        funext i
        have hi : i.1.1 < n - 1 := (Finset.mem_filter.mp i.2).2
        ext
        dsimp [polyIdx, rowIdx, idx0]
        rw [dif_pos hi]
    rw [← Finset.sum_subset (s₁ := {idx0}) (Finset.singleton_subset_iff.mpr (Finset.mem_univ idx0))]
    · rw [Finset.sum_singleton, if_pos ((heq_idx0 idx0).mpr rfl), one_smul]
      congr 1
      funext i
      have he := hd_eq i
      have hlt : ¬ i.1.1 < n - 1 := by rw [he]; exact Nat.lt_irrefl _
      ext
      dsimp [polyIdx, colIdx, idx0]
      rw [dif_neg hlt]
      exact sum_tupleOfSum (n - 1) a ha s.1 (hs_le s)
    · intro idx _ hne
      rw [Finset.mem_singleton] at hne
      rw [if_neg (mt (heq_idx0 idx).mp hne), zero_smul]
  have hD_le : D ≤ flatteningRank σ (polyMulTensor K n a) := by
    have hinj : Function.Injective colIdx := fun t₁ t₂ h => by
      have hval := congrArg Fin.val (congrFun h ⟨dLast, hdLast_Sc⟩)
      exact Fin.ext hval
    have hli : LinearIndependent K (fun s : Fin D => bSc (colIdx s)) :=
      bSc.linearIndependent.comp _ hinj
    have hsub : Submodule.span K (Set.range (fun s : Fin D => bSc (colIdx s))) ≤
        LinearMap.range (tensorToDualHom K _ _ (splitTensorEquiv σ tPoly)) := by
      rw [Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      exact ⟨bS.dualBasis (rowIdx s), hf_eval s⟩
    have hcard_span : Module.finrank K ↥(Submodule.span K (Set.range (fun s : Fin D => bSc (colIdx s)))) = D :=
      (finrank_span_eq_card hli).trans (Fintype.card_fin D)
    have h_eq : LinearMap.range (flatteningMap σ (polyMulTensor K n a)) =
        LinearMap.range (tensorToDualHom K _ _ (splitTensorEquiv σ tPoly)) := rfl
    unfold flatteningRank
    rw [h_eq, ← hcard_span]
    exact Submodule.finrank_mono hsub
  exact Nat.le_antisymm hle_D hD_le

private noncomputable def lagrangeBasis {K : Type u} [Field K] {D : ℕ}
    (ξ : Fin D ↪ K) (r : Fin D) : Polynomial K :=
  ∏ s ∈ Finset.univ.erase r, Polynomial.C (ξ r - ξ s)⁻¹ * (Polynomial.X - Polynomial.C (ξ s))

private lemma lagrangeBasis_eval_self {K : Type u} [Field K] {D : ℕ}
    (ξ : Fin D ↪ K) (r : Fin D) :
    (lagrangeBasis ξ r).eval (ξ r) = 1 := by
  dsimp [lagrangeBasis]
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_one fun s hs => ?_
  have hne : ξ r - ξ s ≠ 0 := sub_ne_zero.mpr (ξ.injective.ne (Finset.ne_of_mem_erase hs).symm)
  simp [hne]

private lemma lagrangeBasis_eval_ne {K : Type u} [Field K] {D : ℕ}
    (ξ : Fin D ↪ K) {r t : Fin D} (hrt : r ≠ t) :
    (lagrangeBasis ξ r).eval (ξ t) = 0 := by
  dsimp [lagrangeBasis]
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hrt.symm, Finset.mem_univ t⟩) ?_
  simp

private lemma lagrangeBasis_natDegree_lt {K : Type u} [Field K] {D : ℕ} (hD : 0 < D)
    (ξ : Fin D ↪ K) (r : Fin D) :
    (lagrangeBasis ξ r).natDegree < D := by
  dsimp [lagrangeBasis]
  refine (Polynomial.natDegree_prod_le _ _).trans_lt ?_
  have hterm : ∀ s ∈ Finset.univ.erase r,
      (Polynomial.C (ξ r - ξ s)⁻¹ * (Polynomial.X - Polynomial.C (ξ s))).natDegree ≤ 1 := fun s _ =>
    (Polynomial.natDegree_mul_le).trans (by
      rw [Polynomial.natDegree_C, zero_add]
      exact (Polynomial.natDegree_sub_le _ _).trans (by simp))
  refine (Finset.sum_le_sum hterm).trans_lt ?_
  rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ r),
    Finset.card_univ, Fintype.card_fin]
  omega

private lemma sum_lagrangeBasis_mul_pow {K : Type u} [Field K] {D : ℕ} (hD : 0 < D)
    (ξ : Fin D ↪ K) (k : ℕ) (hk : k < D) :
    ∑ r : Fin D, (ξ r) ^ k • lagrangeBasis ξ r = Polynomial.X ^ k := by
  classical
  let P : Polynomial K := ∑ r : Fin D, Polynomial.C ((ξ r) ^ k) * lagrangeBasis ξ r
  have hP_eq : P = ∑ r : Fin D, (ξ r) ^ k • lagrangeBasis ξ r := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Polynomial.smul_eq_C_mul]
  rw [← hP_eq]
  have hdeg : (P - Polynomial.X ^ k).natDegree < D := by
    refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · have hlt_list : ∀ r ∈ (Finset.univ : Finset (Fin D)),
          (Polynomial.C (ξ r ^ k) * lagrangeBasis ξ r).natDegree ≤ D - 1 := fun r _ =>
        Nat.le_sub_one_of_lt ((Polynomial.natDegree_C_mul_le _ _).trans_lt
          (lagrangeBasis_natDegree_lt hD ξ r))
      exact (Polynomial.natDegree_sum_le_of_forall_le _ _ hlt_list).trans_lt (by omega)
    · simpa using hk
  by_contra hne
  have hsub_ne : P - Polynomial.X ^ k ≠ 0 := sub_ne_zero.mpr hne
  have hroots : ∀ r : Fin D, (P - Polynomial.X ^ k).IsRoot (ξ r) := fun r => by
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    dsimp [P]
    rw [Polynomial.eval_finsetSum]
    have hsum : ∑ s : Fin D, (Polynomial.C (ξ s ^ k) * lagrangeBasis ξ s).eval (ξ r) =
        ξ r ^ k := by
      rw [← Finset.sum_subset (s₁ := {r}) (Finset.singleton_subset_iff.mpr (Finset.mem_univ r))]
      · simp [lagrangeBasis_eval_self]
      · intro s _ hs
        rw [Finset.mem_singleton] at hs
        simp [lagrangeBasis_eval_ne ξ hs]
    rw [hsum, sub_self]
  have hcard : D ≤ (P - Polynomial.X ^ k).roots.card := by
    have hsub : (Finset.univ.image ξ).val ≤ (P - Polynomial.X ^ k).roots := by
      rw [Multiset.le_iff_subset (Finset.univ.image ξ).nodup]
      intro x hx
      rw [Finset.mem_val, Finset.mem_image] at hx
      obtain ⟨r, _, rfl⟩ := hx
      exact (Polynomial.mem_roots hsub_ne).mpr (hroots r)
    have h1 := Multiset.card_le_card hsub
    rwa [Finset.card_val, Finset.card_image_of_injective _ ξ.injective, Finset.card_univ,
      Fintype.card_fin] at h1
  have hle := Polynomial.card_roots' (P - Polynomial.X ^ k)
  omega

private lemma polyMulTensor_restrict_of_inj {K : Type u} [Field K] {n : ℕ} (hn : 1 < n)
    (a : Fin (n - 1) → ℕ) (_ha : ∀ j, 0 < a j)
    (ξ : Fin (1 + ∑ j, (a j - 1)) ↪ K) :
    TensorObj.Restrict (polyMulTensor K n a)
      (TensorObj.diagObj K n (1 + ∑ j, (a j - 1))) := by
  set D := 1 + ∑ j, (a j - 1)
  have hD : 0 < D := by dsimp [D]; omega
  let f : ∀ d : Fin n, (Fin D → K) →ₗ[K] (Fin (polyDims a d) → K) := fun d =>
    if hd : d.1 < n - 1 then
      { toFun := fun v j => ∑ r : Fin D, v r * (ξ r) ^ j.1
        map_add' := fun v₁ v₂ => by ext j; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c v => by ext j; simp [mul_assoc, Finset.mul_sum] }
    else
      { toFun := fun v s => ∑ r : Fin D, v r * (lagrangeBasis ξ r).coeff s.1
        map_add' := fun v₁ v₂ => by ext s; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c v => by ext s; simp [mul_assoc, Finset.mul_sum] }
  refine ⟨f, ?_⟩
  have hf_single : ∀ (r : Fin D) (d : Fin n),
      f d (Pi.single r (1 : K)) =
        if hd : d.1 < n - 1 then (fun j : Fin (polyDims a d) => (ξ r) ^ j.1)
        else (fun s : Fin (polyDims a d) => (lagrangeBasis ξ r).coeff s.1) := fun r d => by
    dsimp [f]
    split_ifs with hd
    · ext j; simp [Pi.single_apply]
    · ext s; simp [Pi.single_apply]
  let b (d : Fin n) : Module.Basis (Fin (polyDims a d)) K (Fin (polyDims a d) → K) :=
    Pi.basisFun K (Fin (polyDims a d))
  let B := Basis.piTensorProduct b
  let tDiag : PiTensorProduct K (fun _ : Fin n => Fin D → K) :=
    ∑ r : Fin D, PiTensorProduct.tprod K (fun _ => (Pi.single r (1 : K) : Fin D → K))
  let tPoly : PiTensorProduct K (fun d : Fin n => Fin (polyDims a d) → K) :=
    ∑ idx : ((j : Fin (n - 1)) → Fin (a j)),
      PiTensorProduct.tprod K (fun d => (Pi.single (polyIdx a idx d) (1 : K) : Fin (polyDims a d) → K))
  change PiTensorProduct.map f tDiag = tPoly
  dsimp only [tDiag]
  rw [map_sum]
  have hterm : ∀ r : Fin D,
      PiTensorProduct.map f (PiTensorProduct.tprod K (fun _ => (Pi.single r (1 : K) : Fin D → K))) =
      ∑ j : (d : Fin n) → Fin (polyDims a d),
        (∏ d : Fin n, if hd : d.1 < n - 1 then (ξ r) ^ (j d).1
          else (lagrangeBasis ξ r).coeff (j d).1) • B j := by
    intro r
    rw [PiTensorProduct.map_tprod]
    have hdec : ∀ d : Fin n, f d (Pi.single r (1 : K)) =
        ∑ k : Fin (polyDims a d),
          (if hd : d.1 < n - 1 then (ξ r) ^ k.1 else (lagrangeBasis ξ r).coeff k.1) • b d k := by
      intro d
      rw [hf_single r d]
      funext m
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, b, Pi.basisFun_apply,
        Pi.single_apply]
      split_ifs <;> simp
    have hfun : (fun d : Fin n => f d (Pi.single r (1 : K))) =
        fun d => ∑ k : Fin (polyDims a d),
          (if hd : d.1 < n - 1 then (ξ r) ^ k.1 else (lagrangeBasis ξ r).coeff k.1) • b d k :=
      funext hdec
    rw [hfun, MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MultilinearMap.map_smul_univ]
    congr 1
    dsimp only [B]
    rw [Basis.piTensorProduct_apply]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hpoly : tPoly =
      ∑ j : (d : Fin n) → Fin (polyDims a d),
        (if (j ⟨n - 1, by omega⟩).1 = ∑ m : Fin (n - 1), (j ⟨m.1, by omega⟩).1
          then (1 : K) else 0) • B j := by
    dsimp only [tPoly]
    have hsingle : ∀ idx : (m : Fin (n - 1)) → Fin (a m),
        PiTensorProduct.tprod K (fun d => (Pi.single (polyIdx a idx d) (1 : K) : Fin (polyDims a d) → K)) =
        B (polyIdx a idx) := fun idx => by
      dsimp only [B]
      rw [Basis.piTensorProduct_apply]
      congr 1; funext d; exact (Pi.basisFun_apply K _ _).symm
    simp_rw [hsingle]
    rw [← Finset.sum_subset (s₁ := Finset.univ.image (polyIdx a))
      (Finset.subset_univ _)]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun idx _ => ?_
        have heq : (polyIdx a idx ⟨n - 1, by omega⟩).1 =
            ∑ m : Fin (n - 1), (polyIdx a idx ⟨m.1, by omega⟩).1 := by
          change (if h : n - 1 < n - 1 then _ else ∑ m : Fin (n - 1), (idx m : ℕ)) = _
          rw [dif_neg (Nat.lt_irrefl _)]
          refine Finset.sum_congr rfl fun m _ => ?_
          change (idx m : ℕ) = if h : m.1 < n - 1 then (idx ⟨m.1, h⟩ : ℕ) else _
          rw [dif_pos m.2]
        rw [if_pos heq, one_smul]
      · intro idx₁ _ idx₂ _ h
        funext m
        have hval := congrArg Fin.val (congrFun h ⟨m.1, by omega⟩)
        change (if h : m.1 < n - 1 then (idx₁ ⟨m.1, h⟩ : ℕ) else _) =
          (if h : m.1 < n - 1 then (idx₂ ⟨m.1, h⟩ : ℕ) else _) at hval
        rw [dif_pos m.2, dif_pos m.2] at hval
        exact Fin.ext hval
    · intro j _ hnot
      by_cases heq : (j ⟨n - 1, by omega⟩).1 = ∑ m : Fin (n - 1), (j ⟨m.1, by omega⟩).1
      · exfalso; apply hnot; rw [Finset.mem_image]
        let idx : (m : Fin (n - 1)) → Fin (a m) := fun m =>
          Fin.cast (by rw [polyDims, dif_pos m.2]) (j ⟨m.1, by omega⟩)
        refine ⟨idx, Finset.mem_univ _, funext fun d => ?_⟩
        ext
        dsimp [polyIdx, idx]
        split_ifs with hd
        · rfl
        · have hd_val : d.1 = n - 1 := by have := d.2; omega
          have hd_eq : d = ⟨n - 1, by omega⟩ := Fin.ext hd_val
          rw [hd_eq, heq]
      · rw [if_neg heq, zero_smul]
  rw [hpoly]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  let dLast : Fin n := ⟨n - 1, by omega⟩
  have hdLast_not : ¬ dLast.1 < n - 1 := Nat.lt_irrefl _
  let emb : Fin (n - 1) ↪ Fin n := ⟨fun m => ⟨m.1, by omega⟩,
    fun m₁ m₂ h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)⟩
  have huniv : (Finset.univ : Finset (Fin n)) = insert dLast (Finset.univ.map emb) := by
    ext d
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and, true_iff]
    by_cases hd : d.1 < n - 1
    · exact .inr ⟨⟨d.1, hd⟩, Fin.ext rfl⟩
    · exact .inl (Fin.ext (by have := d.2; dsimp [dLast]; omega))
  have hdLast_not_mem : dLast ∉ Finset.univ.map emb := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    rintro ⟨m, hm⟩
    have : m.1 = n - 1 := congrArg (Fin.val : Fin n → ℕ) hm
    omega
  have hprod : ∀ r : Fin D,
      (∏ d : Fin n, if hd : d.1 < n - 1 then (ξ r) ^ (j d).1
        else (lagrangeBasis ξ r).coeff (j d).1) =
      (ξ r) ^ (∑ m : Fin (n - 1), (j ⟨m.1, by omega⟩).1) *
        (lagrangeBasis ξ r).coeff (j dLast).1 := fun r => by
    rw [huniv, Finset.prod_insert hdLast_not_mem, Finset.prod_map, dif_neg hdLast_not]
    have hpow : ∏ m : Fin (n - 1), (if hd : (emb m).1 < n - 1 then (ξ r) ^ (j (emb m)).1
        else (lagrangeBasis ξ r).coeff (j (emb m)).1) =
        (ξ r) ^ (∑ m : Fin (n - 1), (j ⟨m.1, by omega⟩).1) := by
      have h1 : ∀ m : Fin (n - 1), (if hd : (emb m).1 < n - 1 then (ξ r) ^ (j (emb m)).1
          else (lagrangeBasis ξ r).coeff (j (emb m)).1) = (ξ r) ^ (j ⟨m.1, by omega⟩).1 := fun m =>
        dif_pos m.2
      simp_rw [h1, Finset.prod_pow_eq_pow_sum]
    rw [hpow, mul_comm]
  simp_rw [hprod]
  set k := ∑ m : Fin (n - 1), (j ⟨m.1, by omega⟩).1
  have hk_lt : k < D := by
    have hle : ∑ m : Fin (n - 1), (j ⟨m.1, by omega⟩).1 ≤ ∑ m : Fin (n - 1), (a m - 1) := by
      refine Finset.sum_le_sum fun m _ => ?_
      have hm : (j ⟨m.1, by omega⟩).1 < a m := by
        convert (j ⟨m.1, by omega⟩).2
        simp [polyDims, m.2]
      omega
    dsimp [D] at *; omega
  have hcoeff := congrArg (fun p : Polynomial K => p.coeff (j dLast).1)
    (sum_lagrangeBasis_mul_pow hD ξ k hk_lt)
  rw [Polynomial.finsetSum_coeff] at hcoeff
  simp only [Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_X_pow] at hcoeff
  exact hcoeff.trans (by simp [dLast])

private lemma prod_polynomial_coeff {K : Type u} [Field K] :
    ∀ (m : ℕ) (p : Fin m → Polynomial K) (s : ℕ),
      (∏ d : Fin m, p d).coeff s =
        ∑ u ∈ Finset.Nat.antidiagonalTuple m s, ∏ d : Fin m, (p d).coeff (u d)
  | 0, p, 0 => by simp
  | 0, p, s + 1 => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Polynomial.coeff_one]
    rw [if_neg (Nat.succ_ne_zero s)]
    symm
    refine Finset.sum_eq_zero fun u hu => ?_
    have := Finset.Nat.mem_antidiagonalTuple.mp hu
    simp at this
  | m + 1, p, s => by
    rw [Fin.prod_univ_succ, Polynomial.coeff_mul]
    let S₁ := {x : ℕ × ℕ // x ∈ antidiagonal s}
    let S₂ := Σ ni : S₁, {y : Fin m → ℕ // y ∈ Finset.Nat.antidiagonalTuple m ni.1.2}
    let S₃ := {u : Fin (m + 1) → ℕ // u ∈ Finset.Nat.antidiagonalTuple (m + 1) s}
    let e : S₂ ≃ S₃ :=
      { toFun := fun ⟨ni, y⟩ => ⟨Fin.cons ni.1.1 y.1, Finset.Nat.mem_antidiagonalTuple.mpr <| by
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          rw [Finset.Nat.mem_antidiagonalTuple.mp y.2]
          exact mem_antidiagonal.mp ni.2⟩
        invFun := fun ⟨u, hu⟩ =>
          ⟨⟨(u 0, ∑ i : Fin m, u i.succ), mem_antidiagonal.mpr <| by
            have := Finset.Nat.mem_antidiagonalTuple.mp hu
            rwa [Fin.sum_univ_succ] at this⟩,
           ⟨fun i => u i.succ, Finset.Nat.mem_antidiagonalTuple.mpr rfl⟩⟩
        left_inv := fun ⟨⟨⟨a, b⟩, hab⟩, ⟨y, hy⟩⟩ => by
          have hy_sum := Finset.Nat.mem_antidiagonalTuple.mp hy
          have hfn : (fun i : Fin m => @Fin.cons m (fun _ => ℕ) a y i.succ) = y :=
            funext (Fin.cons_succ (α := fun _ => ℕ) a y)
          have h1 : (@Fin.cons m (fun _ => ℕ) a y 0,
              ∑ i : Fin m, @Fin.cons m (fun _ => ℕ) a y i.succ) = (a, b) := by
            simp [hy_sum]
          refine Sigma.ext (Subtype.ext h1) ?_
          refine (Subtype.heq_iff_coe_eq (fun _ => by dsimp; simp [hy_sum])).mpr hfn
        right_inv := fun ⟨u, _⟩ => by ext i; refine Fin.cases rfl (fun _ => rfl) i }
    rw [← Finset.sum_attach (antidiagonal s), ← Finset.univ_eq_attach]
    have hrhs : ∑ ni : S₁, (p 0).coeff ni.1.1 * (∏ i : Fin m, p i.succ).coeff ni.1.2 =
        ∑ x : S₂, (p 0).coeff x.1.1.1 * ∏ i : Fin m, (p i.succ).coeff (x.2.1 i) := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun ni _ => ?_
      rw [prod_polynomial_coeff m (fun i => p i.succ) ni.1.2, Finset.mul_sum]
      exact (Finset.sum_attach (Finset.Nat.antidiagonalTuple m ni.1.2)
        (fun y => (p 0).coeff ni.1.1 * ∏ i : Fin m, (p i.succ).coeff (y i))).symm
    change (∑ ni : S₁, (p 0).coeff ni.1.1 * (∏ i : Fin m, p i.succ).coeff ni.1.2) = _
    rw [hrhs, Fintype.sum_equiv e _ (fun u => ∏ d : Fin (m + 1), (p d).coeff (u.1 d))
      (fun ⟨ni, y⟩ => by rw [Fin.prod_univ_succ]; rfl)]
    exact (Finset.sum_attach (Finset.Nat.antidiagonalTuple (m + 1) s)
      (fun u => ∏ d : Fin (m + 1), (p d).coeff (u d)))

private lemma degenerates_of_polyMatrix {K : Type u} [Field K] {n : ℕ} (hn : 1 < n)
    (a : Fin (n - 1) → ℕ) (D : ℕ)
    (B : ∀ d : Fin n, Matrix (Fin (polyDims a d)) (Fin D) (Polynomial K))
    (f : Polynomial K) (hf_ne : f ≠ 0)
    (hpoly_id : ∀ j : (d : Fin n) → Fin (polyDims a d),
      (∑ r : Fin D, ∏ d : Fin n, B d (j d) r) =
        f * Polynomial.C (if (j ⟨n - 1, by omega⟩).1 = ∑ m : Fin (n - 1), (j ⟨m.1, by omega⟩).1
          then (1 : K) else 0)) :
    Degenerates (polyMulTensor K n a) (TensorObj.diagObj K n D) := by
  let deg0 : ℕ := f.natTrailingDegree
  let c0 : K := f.coeff deg0
  have hc0_ne : c0 ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hf_ne
  let d0 : Fin n := ⟨0, by omega⟩
  let B' : ∀ d : Fin n, Matrix (Fin (polyDims a d)) (Fin D) (Polynomial K) := fun d =>
    Matrix.of fun j r => (if d = d0 then Polynomial.C c0⁻¹ else 1) * B d j r
  obtain ⟨degBound, hdegBound'⟩ :=
    (Set.toFinite (Set.range fun x : (Σ d : Fin n, Fin (polyDims a d) × Fin D) =>
      (B' x.1 x.2.1 x.2.2).natDegree)).bddAbove
  have hdegBound : ∀ d j r, (B' d j r).natDegree ≤ degBound := fun d j r =>
    hdegBound' ⟨⟨d, j, r⟩, rfl⟩
  let bK (d : Fin n) : Module.Basis (Fin (polyDims a d)) K (Fin (polyDims a d) → K) :=
    Pi.basisFun K (Fin (polyDims a d))
  let BK := Basis.piTensorProduct bK
  let mapAt (d : Fin n) (k : ℕ) : (Fin D → K) →ₗ[K] (Fin (polyDims a d) → K) :=
    { toFun := fun v j => ∑ r : Fin D, v r * (B' d j r).coeff k
      map_add' := fun v₁ v₂ => by funext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by funext j; simp [mul_assoc, Finset.mul_sum] }
  let tDiagK : PiTensorProduct K (fun _ : Fin n => Fin D → K) :=
    ∑ r : Fin D, PiTensorProduct.tprod K (fun _ => (Pi.single r (1 : K) : Fin D → K))
  let Φ : PolyFamily (polyMulTensor K n a) (TensorObj.diagObj K n D) :=
    { A := fun d => ∑ k ∈ Finset.range (degBound + 1), Finsupp.single k (mapAt d k) }
  have hΦ_eq : ∀ (d : Fin n) (k : ℕ),
      (Φ.A d k : (Fin D → K) →ₗ[K] (Fin (polyDims a d) → K)) =
        if k ≤ degBound then mapAt d k else 0 := fun d k => by
    have hsum : Φ.A d k = ∑ i ∈ Finset.range (degBound + 1),
        (Finsupp.single i (mapAt d i : (TensorObj.diagObj K n D).V d →ₗ[K] (polyMulTensor K n a).V d)) k := by
      dsimp only [Φ]; exact Finsupp.finsetSum_apply _ _ k
    change (Φ.A d k : (TensorObj.diagObj K n D).V d →ₗ[K] (polyMulTensor K n a).V d) = _
    rw [hsum]
    by_cases hk : k ∈ Finset.range (degBound + 1)
    · have hk_le : k ≤ degBound := by rw [Finset.mem_range] at hk; omega
      rw [if_pos hk_le, ← Finset.sum_subset (s₁ := {k}) (Finset.singleton_subset_iff.mpr hk)]
      · rw [Finset.sum_singleton, Finsupp.single_eq_same]
      · intro k' _ hk'; rw [Finset.mem_singleton] at hk'
        exact Finsupp.single_eq_of_ne (Ne.symm hk')
    · have hk_gt : ¬ k ≤ degBound := by rw [Finset.mem_range] at hk; omega
      rw [if_neg hk_gt]
      refine Finset.sum_eq_zero fun k' hk' => ?_
      have hne : k' ≠ k := fun h => hk (h ▸ hk')
      exact Finsupp.single_eq_of_ne (Ne.symm hne)
  have hΦ_apply : ∀ (d : Fin n) (k : ℕ) (v : Fin D → K) (j : Fin (polyDims a d)),
      (if k ≤ degBound then mapAt d k else 0) v j = ∑ r : Fin D, v r * (B' d j r).coeff k := fun d k v j => by
    split_ifs with hk
    · rfl
    · have hk_gt : degBound < k := by omega
      have h0 : ∀ r : Fin D, (B' d j r).coeff k = 0 := fun r =>
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdegBound d j r) hk_gt)
      simp [h0]
  have hcoeff_eq : ∀ k : ℕ, Φ.coeff k =
      ∑ j : (d : Fin n) → Fin (polyDims a d),
        ((∑ r : Fin D, ∏ d : Fin n, B' d (j d) r).coeff k) • BK j := by
    intro k
    let g_u : (Fin n → ℕ) → ∀ d : Fin n, (Fin D → K) →ₗ[K] (Fin (polyDims a d) → K) := fun u d =>
      if u d ≤ degBound then mapAt d (u d) else 0
    have hcoeff_g : Φ.coeff k =
        (Finset.Nat.antidiagonalTuple n k).sum (fun u => PiTensorProduct.map (g_u u) tDiagK) := by
      dsimp only [PolyFamily.coeff]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hfun_eq : (fun d => Φ.A d (u d)) = g_u u := funext fun d => hΦ_eq d (u d)
      change PiTensorProduct.map (fun d => Φ.A d (u d)) tDiagK = PiTensorProduct.map (g_u u) tDiagK
      rw [hfun_eq]
      rfl
    rw [hcoeff_g]
    dsimp only [tDiagK]
    simp_rw [map_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ r : Fin D,
        (∑ u ∈ Finset.Nat.antidiagonalTuple n k,
          PiTensorProduct.map (g_u u) (PiTensorProduct.tprod K (fun _ => Pi.single r 1))) =
        ∑ j : (d : Fin n) → Fin (polyDims a d),
          ((∏ d : Fin n, B' d (j d) r).coeff k) • BK j := fun r => by
      have h1 : ∀ u ∈ Finset.Nat.antidiagonalTuple n k,
          PiTensorProduct.map (g_u u) (PiTensorProduct.tprod K (fun _ => Pi.single r 1)) =
          ∑ j : (d : Fin n) → Fin (polyDims a d),
            (∏ d : Fin n, (B' d (j d) r).coeff (u d)) • BK j := fun u _ => by
        rw [PiTensorProduct.map_tprod]
        have hdec : ∀ d : Fin n, g_u u d (Pi.single r 1) =
            ∑ m : Fin (polyDims a d), (B' d m r).coeff (u d) • bK d m := fun d => by
          funext i
          dsimp only [g_u]
          rw [hΦ_apply]
          simp [bK, Pi.single_apply]
        have hfun : (fun d : Fin n => g_u u d (Pi.single r 1)) =
            fun d => ∑ m : Fin (polyDims a d), (B' d m r).coeff (u d) • bK d m := funext hdec
        rw [hfun, MultilinearMap.map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [MultilinearMap.map_smul_univ]
        congr 1
        dsimp only [BK]
        rw [Basis.piTensorProduct_apply]
      rw [Finset.sum_congr rfl fun u hu => h1 u hu]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_smul]
      congr 1
      clear h1
      exact (prod_polynomial_coeff n (fun d => B' d (j d) r) k).symm
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_smul, Polynomial.finsetSum_coeff]
  have hP_eq : ∀ j : (d : Fin n) → Fin (polyDims a d),
      (∑ r : Fin D, ∏ d : Fin n, B' d (j d) r) =
      Polynomial.C (c0⁻¹ * (if (j ⟨n - 1, by omega⟩).1 = ∑ m : Fin (n - 1), (j ⟨m.1, by omega⟩).1
        then (1 : K) else 0)) * f := fun j => by
    have hprod : ∀ r : Fin D, ∏ d : Fin n, B' d (j d) r =
        Polynomial.C c0⁻¹ * ∏ d : Fin n, B d (j d) r := fun r => by
      rw [← Finset.mul_prod_erase Finset.univ (fun d => B' d (j d) r) (Finset.mem_univ d0),
        ← Finset.mul_prod_erase Finset.univ (fun d => B d (j d) r) (Finset.mem_univ d0)]
      have h0 : B' d0 (j d0) r = Polynomial.C c0⁻¹ * B d0 (j d0) r := by simp [B']
      have hrest : ∏ d ∈ Finset.univ.erase d0, B' d (j d) r =
          ∏ d ∈ Finset.univ.erase d0, B d (j d) r :=
        Finset.prod_congr rfl fun d hd => by simp [B', Finset.ne_of_mem_erase hd]
      rw [h0, hrest]; ring
    simp_rw [hprod, ← Finset.mul_sum, hpoly_id j, Polynomial.C_mul]
    ring
  refine ⟨deg0, Φ, fun k hk => ?_, ?_⟩
  · rw [hcoeff_eq k]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hP_eq j, Polynomial.coeff_C_mul]
    have hft0 : f.coeff k = 0 := by
      apply Polynomial.coeff_eq_zero_of_lt_trailingDegree
      rw [Polynomial.trailingDegree_eq_natTrailingDegree hf_ne]
      exact_mod_cast hk
    rw [hft0, mul_zero]; simp; rfl
  · rw [hcoeff_eq deg0]
    have hterm_eq : ∀ j : (d : Fin n) → Fin (polyDims a d),
        ((∑ r : Fin D, ∏ d : Fin n, B' d (j d) r).coeff deg0) =
        if (j ⟨n - 1, by omega⟩).1 = ∑ m : Fin (n - 1), (j ⟨m.1, by omega⟩).1
        then (1 : K) else 0 := fun j => by
      rw [hP_eq j, Polynomial.coeff_C_mul]
      change c0⁻¹ * (if (j ⟨n - 1, by omega⟩).1 = ∑ m : Fin (n - 1), (j ⟨m.1, by omega⟩).1
          then (1 : K) else 0) * c0 = _
      split_ifs <;> simp [c0, hc0_ne]
    simp_rw [hterm_eq]
    let tPolyK : PiTensorProduct K (fun d : Fin n => Fin (polyDims a d) → K) :=
      ∑ idx : ((j : Fin (n - 1)) → Fin (a j)),
        PiTensorProduct.tprod K (fun d => (Pi.single (polyIdx a idx d) (1 : K) : Fin (polyDims a d) → K))
    change _ = tPolyK
    dsimp only [tPolyK]
    have hsingle : ∀ idx : (m : Fin (n - 1)) → Fin (a m),
        PiTensorProduct.tprod K (fun d => (Pi.single (polyIdx a idx d) (1 : K) : Fin (polyDims a d) → K)) =
        BK (polyIdx a idx) := fun idx => by
      dsimp only [BK]
      rw [Basis.piTensorProduct_apply]
      congr 1; funext d; exact (Pi.basisFun_apply K _ _).symm
    simp_rw [hsingle]
    rw [← Finset.sum_subset (s₁ := Finset.univ.image (polyIdx a)) (Finset.subset_univ _)]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun idx _ => ?_
        have heq : (polyIdx a idx ⟨n - 1, by omega⟩).1 =
            ∑ m : Fin (n - 1), (polyIdx a idx ⟨m.1, by omega⟩).1 := by
          change (if h : n - 1 < n - 1 then _ else ∑ m : Fin (n - 1), (idx m : ℕ)) = _
          rw [dif_neg (Nat.lt_irrefl _)]
          refine Finset.sum_congr rfl fun m _ => ?_
          change (idx m : ℕ) = if h : m.1 < n - 1 then (idx ⟨m.1, h⟩ : ℕ) else _
          rw [dif_pos m.2]
        rw [if_pos heq, one_smul]
      · intro idx₁ _ idx₂ _ h
        funext m
        have hval := congrArg Fin.val (congrFun h ⟨m.1, by omega⟩)
        change (if h : m.1 < n - 1 then (idx₁ ⟨m.1, h⟩ : ℕ) else _) =
          (if h : m.1 < n - 1 then (idx₂ ⟨m.1, h⟩ : ℕ) else _) at hval
        rw [dif_pos m.2, dif_pos m.2] at hval
        exact Fin.ext hval
    · intro j _ hnot
      by_cases heq : (j ⟨n - 1, by omega⟩).1 = ∑ m : Fin (n - 1), (j ⟨m.1, by omega⟩).1
      · exfalso; apply hnot; rw [Finset.mem_image]
        let idx : (m : Fin (n - 1)) → Fin (a m) := fun m =>
          Fin.cast (by rw [polyDims, dif_pos m.2]) (j ⟨m.1, by omega⟩)
        refine ⟨idx, Finset.mem_univ _, funext fun d => ?_⟩
        ext
        dsimp [polyIdx, idx]
        split_ifs with hd
        · rfl
        · have hd_val : d.1 = n - 1 := by have := d.2; omega
          have hd_eq : d = ⟨n - 1, by omega⟩ := Fin.ext hd_val
          rw [hd_eq, heq]
      · rw [if_neg heq, zero_smul]

private lemma degenerates_polyMulTensor {K : Type u} [Field K] {n : ℕ} (hn : 1 < n)
    (a : Fin (n - 1) → ℕ) (ha : ∀ j, 0 < a j) :
    Degenerates (polyMulTensor K n a) (TensorObj.diagObj K n (1 + ∑ j, (a j - 1))) := by
  set D := 1 + ∑ j, (a j - 1)
  have hD : 0 < D := by dsimp [D]; omega
  let ξ_RF : Fin D ↪ RatFunc K :=
    ⟨fun r => algebraMap (Polynomial K) (RatFunc K) (Polynomial.X ^ r.1), fun r₁ r₂ h => by
      have hp := RatFunc.algebraMap_injective K h
      have hd := congrArg Polynomial.natDegree hp
      simp only [Polynomial.natDegree_X_pow] at hd
      exact Fin.ext hd⟩
  obtain ⟨L, hL⟩ := polyMulTensor_restrict_of_inj (K := RatFunc K) hn a ha ξ_RF
  let M : ∀ d : Fin n, Matrix (Fin (polyDims a d)) (Fin D) (RatFunc K) := fun d =>
    Matrix.of fun j r => L d (Pi.single r 1) j
  let f_leg : Fin n → Polynomial K := fun d =>
    ∏ p : Fin (polyDims a d) × Fin D, (M d p.1 p.2).denom
  have hf_leg_ne : ∀ d, f_leg d ≠ 0 := fun d =>
    Finset.prod_ne_zero_iff.mpr fun p _ => RatFunc.denom_ne_zero _
  let B : ∀ d : Fin n, Matrix (Fin (polyDims a d)) (Fin D) (Polynomial K) := fun d =>
    Matrix.of fun j r => (M d j r).num * ∏ p ∈ Finset.univ.erase (j, r), (M d p.1 p.2).denom
  have hB_eq : ∀ (d : Fin n) (j : Fin (polyDims a d)) (r : Fin D),
      algebraMap (Polynomial K) (RatFunc K) (B d j r) =
        algebraMap (Polynomial K) (RatFunc K) (f_leg d) * M d j r := fun d j r => by
    have hf_split : f_leg d =
        (M d j r).denom * ∏ p ∈ Finset.univ.erase (j, r), (M d p.1 p.2).denom :=
      (Finset.mul_prod_erase Finset.univ
        (fun p : Fin (polyDims a d) × Fin D => (M d p.1 p.2).denom) (Finset.mem_univ (j, r))).symm
    have hden_ne : algebraMap (Polynomial K) (RatFunc K) (M d j r).denom ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr (RatFunc.denom_ne_zero _)
    have hnum : algebraMap (Polynomial K) (RatFunc K) (M d j r).num =
        algebraMap (Polynomial K) (RatFunc K) (M d j r).denom * M d j r := by
      have := RatFunc.num_div_denom (M d j r)
      rwa [div_eq_iff hden_ne, mul_comm] at this
    dsimp [B]
    rw [hf_split, map_mul, map_mul, hnum]
    ring
  set f : Polynomial K := ∏ d : Fin n, f_leg d
  have hf_ne : f ≠ 0 := Finset.prod_ne_zero_iff.mpr fun d _ => hf_leg_ne d
  let bRF (d : Fin n) : Module.Basis (Fin (polyDims a d)) (RatFunc K) (Fin (polyDims a d) → RatFunc K) :=
    Pi.basisFun (RatFunc K) (Fin (polyDims a d))
  let BRF := Basis.piTensorProduct bRF
  let tDiagRF : PiTensorProduct (RatFunc K) (fun _ : Fin n => Fin D → RatFunc K) :=
    ∑ r : Fin D, PiTensorProduct.tprod (RatFunc K) (fun _ => (Pi.single r (1 : RatFunc K) : Fin D → RatFunc K))
  let tPolyRF : PiTensorProduct (RatFunc K) (fun d : Fin n => Fin (polyDims a d) → RatFunc K) :=
    ∑ idx : ((j : Fin (n - 1)) → Fin (a j)),
      PiTensorProduct.tprod (RatFunc K)
        (fun d => (Pi.single (polyIdx a idx d) (1 : RatFunc K) : Fin (polyDims a d) → RatFunc K))
  let L' : ∀ d : Fin n, (Fin D → RatFunc K) →ₗ[RatFunc K] (Fin (polyDims a d) → RatFunc K) := L
  have hL' : PiTensorProduct.map L' tDiagRF = tPolyRF := hL
  have hL_coord : ∀ j : (d : Fin n) → Fin (polyDims a d),
      ∑ r : Fin D, (∏ d : Fin n, M d (j d) r) =
        if (j ⟨n - 1, by omega⟩).1 = ∑ m : Fin (n - 1), (j ⟨m.1, by omega⟩).1
        then (1 : RatFunc K) else 0 := by
    intro j
    have hLHS := congrArg (BRF.repr) hL'
    have hLHS_j := congrArg (fun x => x j) hLHS
    have hR : (BRF.repr tPolyRF) j =
        if (j ⟨n - 1, by omega⟩).1 = ∑ m : Fin (n - 1), (j ⟨m.1, by omega⟩).1
        then (1 : RatFunc K) else 0 := by
      dsimp only [tPolyRF]
      have hsingle : ∀ idx : (m : Fin (n - 1)) → Fin (a m),
          PiTensorProduct.tprod (RatFunc K) (fun d => (Pi.single (polyIdx a idx d) (1 : RatFunc K) :
            Fin (polyDims a d) → RatFunc K)) = BRF (polyIdx a idx) := fun idx => by
        dsimp only [BRF]
        rw [Basis.piTensorProduct_apply]
        congr 1; funext d; exact (Pi.basisFun_apply (RatFunc K) _ _).symm
      simp_rw [hsingle, map_sum, Module.Basis.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply,
        Finsupp.single_apply]
      by_cases heq : (j ⟨n - 1, by omega⟩).1 = ∑ m : Fin (n - 1), (j ⟨m.1, by omega⟩).1
      · rw [if_pos heq]
        let idx0 : (m : Fin (n - 1)) → Fin (a m) := fun m =>
          Fin.cast (by rw [polyDims, dif_pos m.2]) (j ⟨m.1, by omega⟩)
        have huniq : ∀ idx, polyIdx a idx = j ↔ idx = idx0 := fun idx => by
          constructor
          · intro h; funext m
            have hval := congrArg Fin.val (congrFun h ⟨m.1, by omega⟩)
            change (if h : m.1 < n - 1 then (idx ⟨m.1, h⟩ : ℕ) else _) = _ at hval
            rw [dif_pos m.2] at hval; exact Fin.ext hval
          · rintro rfl; funext d; ext; dsimp [polyIdx, idx0]; split_ifs with hd
            · rfl
            · have hd_val : d.1 = n - 1 := by have := d.2; omega
              have hd_eq : d = ⟨n - 1, by omega⟩ := Fin.ext hd_val
              rw [hd_eq, heq]
        rw [← Finset.sum_subset (s₁ := {idx0}) (Finset.singleton_subset_iff.mpr (Finset.mem_univ idx0))]
        · rw [Finset.sum_singleton, if_pos ((huniq idx0).mpr rfl)]
        · intro idx _ hne
          rw [Finset.mem_singleton] at hne
          exact if_neg (mt (huniq idx).mp hne)
      · rw [if_neg heq]
        refine Finset.sum_eq_zero fun idx _ => if_neg ?_
        intro h
        apply heq
        have hlast : (polyIdx a idx ⟨n - 1, by omega⟩).1 = (j ⟨n - 1, by omega⟩).1 :=
          congrArg Fin.val (congrFun h ⟨n - 1, by omega⟩)
        have hsum : ∑ m : Fin (n - 1), (polyIdx a idx ⟨m.1, by omega⟩).1 =
            ∑ m : Fin (n - 1), (j ⟨m.1, by omega⟩).1 :=
          Finset.sum_congr rfl fun m _ => congrArg Fin.val (congrFun h ⟨m.1, by omega⟩)
        rw [← hlast, ← hsum]
        change (if h : n - 1 < n - 1 then _ else ∑ m : Fin (n - 1), (idx m : ℕ)) = _
        rw [dif_neg (Nat.lt_irrefl _)]
        refine Finset.sum_congr rfl fun m _ => ?_
        change (idx m : ℕ) = if h : m.1 < n - 1 then (idx ⟨m.1, h⟩ : ℕ) else _
        rw [dif_pos m.2]
    have hL_eval : BRF.repr (PiTensorProduct.map L' tDiagRF) j = ∑ r : Fin D, ∏ d : Fin n, M d (j d) r := by
      dsimp only [tDiagRF]
      rw [map_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [PiTensorProduct.map_tprod]
      have hdec : ∀ d : Fin n, L' d (Pi.single r 1) =
          ∑ k : Fin (polyDims a d), M d k r • bRF d k := fun d => by
        funext m
        rw [Finset.sum_apply, Finset.sum_eq_single m]
        · simp [L', M, bRF, Pi.basisFun_apply]; rfl
        · intro k _ hk; simp [bRF, Pi.basisFun_apply, Ne.symm hk]
        · intro hm; exact absurd (Finset.mem_univ m) hm
      have hfun : (fun d : Fin n => L' d (Pi.single r 1)) =
          fun d => ∑ k : Fin (polyDims a d), M d k r • bRF d k := funext hdec
      rw [hfun, MultilinearMap.map_sum]
      simp_rw [MultilinearMap.map_smul_univ]
      have hb : ∀ k : (d : Fin n) → Fin (polyDims a d),
          PiTensorProduct.tprod (RatFunc K) (fun d => bRF d (k d)) = BRF k := fun k => by
        dsimp only [BRF]; rw [Basis.piTensorProduct_apply]
      simp_rw [hb, map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply]
      rw [← Finset.sum_subset (s₁ := {j}) (Finset.singleton_subset_iff.mpr (Finset.mem_univ j))]
      · simp
      · intro k _ hk; rw [Finset.mem_singleton] at hk; simp [hk]
    rw [← hL_eval, hLHS_j, hR]
  have hpoly_id : ∀ j : (d : Fin n) → Fin (polyDims a d),
      (∑ r : Fin D, ∏ d : Fin n, B d (j d) r) =
        f * Polynomial.C (if (j ⟨n - 1, by omega⟩).1 = ∑ m : Fin (n - 1), (j ⟨m.1, by omega⟩).1
          then (1 : K) else 0) := by
    intro j
    apply RatFunc.algebraMap_injective K
    have halg_C : ∀ x : K,
        algebraMap (Polynomial K) (RatFunc K) (Polynomial.C x) = algebraMap K (RatFunc K) x :=
      fun x => (IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K) x).symm
    rw [map_sum, map_mul, halg_C]
    have hite : algebraMap K (RatFunc K) (if (j ⟨n - 1, by omega⟩).1 =
        ∑ m : Fin (n - 1), (j ⟨m.1, by omega⟩).1 then (1 : K) else 0) =
        if (j ⟨n - 1, by omega⟩).1 = ∑ m : Fin (n - 1), (j ⟨m.1, by omega⟩).1
        then (1 : RatFunc K) else 0 := by
      split_ifs <;> simp
    rw [hite, ← hL_coord j]
    have hf_map : algebraMap (Polynomial K) (RatFunc K) f =
        ∏ d : Fin n, algebraMap (Polynomial K) (RatFunc K) (f_leg d) := map_prod _ _ _
    rw [hf_map, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_prod]
    simp_rw [hB_eq, Finset.prod_mul_distrib]
  exact degenerates_of_polyMatrix hn a D B f hf_ne hpoly_id

lemma tensorRankObj_ge_flatteningRank {K : Type u} [Field K] {d : ℕ}
    (σ : Split (Fin d)) (X : TensorObj K d) :
    flatteningRank σ X ≤ tensorRankObj X := by
  have hne : {r : ℕ | TensorObj.Restrict X (TensorObj.diagObj K d r)}.Nonempty := by
    have hd1 : 1 < d := by
      have hs1 := σ.hS.choose_spec
      have hs2 := σ.hSc.choose_spec
      have hne_pt : σ.hS.choose ≠ σ.hSc.choose := fun h => by
        rw [← h] at hs2
        simp only [Finset.mem_compl] at hs2
        exact hs2 hs1
      have h1 : σ.hS.choose.1 < d := σ.hS.choose.2
      have h2 : σ.hSc.choose.1 < d := σ.hSc.choose.2
      omega
    obtain ⟨r, hr⟩ := MME.StrassenPreorder.rank_set_nonempty (TensorQ.tensorStrassen K d hd1) (TensorQ.toQ X)
    refine ⟨r, ?_⟩
    show TensorObj.Restrict X (TensorObj.diagObj K d r)
    rw [← TensorQ.le_toQ, ← TensorQ.natCast_eq]
    exact hr
  refine le_csInf hne fun r hr => ?_
  calc flatteningRank σ X ≤ flatteningRank σ (TensorObj.diagObj K d r) := flatteningRank_mono σ hr
    _ = r := flatteningRank_diag σ r


theorem lemma_3_2 {K : Type u} [Field K] {n : ℕ} (hn : 1 < n) (a : Fin (n - 1) → ℕ)
    (ha : ∀ j, 0 < a j) :
    MME.tensorAsymptoticRank (polyMulTensor K n a) = ((1 + ∑ j, (a j - 1) : ℕ) : ℝ) ∧
    MME.Degenerates (polyMulTensor K n a) (MME.TensorObj.diagObj K n (1 + ∑ j, (a j - 1))) ∧
    (((1 + ∑ j, (a j - 1) : ℕ) : Cardinal.{u}) ≤ Cardinal.mk K →
      MME.tensorRankObj (polyMulTensor K n a) = 1 + ∑ j, (a j - 1)) := by
  set D := 1 + ∑ j, (a j - 1)
  have hD_pos : 0 < D := by dsimp [D]; omega
  have hdeg : Degenerates (polyMulTensor K n a) (TensorObj.diagObj K n D) :=
    degenerates_polyMulTensor hn a ha
  let σ : Split (Fin n) :=
    { S := Finset.univ.filter fun d : Fin n => d.1 < n - 1
      hS := ⟨⟨0, by omega⟩, by simp; omega⟩
      hSc := ⟨⟨n - 1, by omega⟩, by simp; omega⟩ }
  have hfr : flatteningRank σ (polyMulTensor K n a) = D :=
    flatteningRank_polyMulTensor hn a ha
  have hrk_ge : D ≤ tensorRankObj (polyMulTensor K n a) := by
    rw [← hfr]
    exact tensorRankObj_ge_flatteningRank σ (polyMulTensor K n a)
  have haR_le : tensorAsymptoticRank (polyMulTensor K n a) ≤ (D : ℝ) := by
    refine (degenerates_asymptoticRank_le hn hdeg).trans ?_
    rw [TensorQ.tensorAsymptoticRank_eq hn, ← TensorQ.natCast_eq]
    rw [mme_strassen_duality]
    refine ciSup_le fun φ => ?_
    rw [map_natCast]
  have haR_ge : (D : ℝ) ≤ tensorAsymptoticRank (polyMulTensor K n a) := by
    unfold tensorAsymptoticRank
    refine le_ciInf fun N => ?_
    have hfr_pow : ∀ M : ℕ, 1 ≤ M →
        flatteningRank σ (TensorObj.kronPow (polyMulTensor K n a) M) = D ^ M := fun M hM => by
      induction M, hM using Nat.le_induction with
      | base =>
        rw [TensorObj.kronPow, TensorObj.kronPow, flatteningRank_kron, hfr]
        have h1 : flatteningRank σ (TensorObj.oneObj (K := K) (d := n)) = 1 := by
          have := flatteningRank_diag σ (K := K) 1
          have heq : (TensorObj.diagObj K n 1).Restrict TensorObj.oneObj ∧
              TensorObj.oneObj.Restrict (TensorObj.diagObj K n 1) := by
            constructor
            · let g₁ : ∀ _ : Fin n, K →ₗ[K] (Fin 1 → K) := fun _ =>
                { toFun := fun c _ => c, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
              refine ⟨g₁, ?_⟩
              have ht : PiTensorProduct.map g₁ (PiTensorProduct.tprod K fun _ => (1 : K)) =
                  PiTensorProduct.tprod K fun _ => (Pi.single 0 (1 : K) : Fin 1 → K) := by
                rw [PiTensorProduct.map_tprod]
                congr 1; funext _; funext i; simp [g₁, Fin.fin_one_eq_zero i]
              have hdt : (TensorObj.diagObj K n 1).t =
                  PiTensorProduct.tprod K fun _ => (Pi.single 0 (1 : K) : Fin 1 → K) :=
                Fin.sum_univ_one (fun j => PiTensorProduct.tprod K fun _ => (Pi.single j (1 : K) : Fin 1 → K))
              rw [hdt]
              exact ht
            · let g₂ : ∀ _ : Fin n, (Fin 1 → K) →ₗ[K] K := fun _ =>
                { toFun := fun v => v 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
              refine ⟨g₂, ?_⟩
              have ht : PiTensorProduct.map g₂ (PiTensorProduct.tprod K fun _ => (Pi.single 0 (1 : K) : Fin 1 → K)) =
                  PiTensorProduct.tprod K fun _ => (1 : K) := by
                rw [PiTensorProduct.map_tprod]
                rfl
              have hdt : (TensorObj.diagObj K n 1).t =
                  PiTensorProduct.tprod K fun _ => (Pi.single 0 (1 : K) : Fin 1 → K) :=
                Fin.sum_univ_one (fun j => PiTensorProduct.tprod K fun _ => (Pi.single j (1 : K) : Fin 1 → K))
              rw [hdt]
              exact ht
          have hle1 := flatteningRank_mono σ heq.1
          have hle2 := flatteningRank_mono σ heq.2
          omega
        rw [h1, mul_one, pow_one]
      | succ m _ ih =>
        rw [TensorObj.kronPow, flatteningRank_kron, hfr, ih, pow_succ']
    have hle : D ^ (N + 1) ≤ tensorRankObj (TensorObj.kronPow (polyMulTensor K n a) (N + 1)) := by
      rw [← hfr_pow (N + 1) (Nat.succ_pos N)]
      exact tensorRankObj_ge_flatteningRank σ _
    have hleR : ((D ^ (N + 1) : ℕ) : ℝ) ≤
        (tensorRankObj (TensorObj.kronPow (polyMulTensor K n a) (N + 1)) : ℝ) := by
      exact_mod_cast hle
    have hrpow := Real.rpow_le_rpow (by positivity) hleR (by positivity : (0 : ℝ) ≤ 1 / (N + 1))
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    calc (D : ℝ) = ((D : ℝ) ^ (N + 1 : ℕ)) ^ ((1 : ℝ) / ((N : ℝ) + 1)) := by
          rw [← Real.rpow_natCast (D : ℝ) (N + 1), ← Real.rpow_mul (by positivity)]
          push_cast; rw [mul_one_div_cancel hN1.ne', Real.rpow_one]
      _ ≤ (tensorRankObj (TensorObj.kronPow (polyMulTensor K n a) (N + 1)) : ℝ) ^
            ((1 : ℝ) / ((N : ℝ) + 1)) := by
          push_cast at hrpow; exact hrpow
  refine ⟨le_antisymm haR_le haR_ge, hdeg, fun hcard => ?_⟩
  have hcard' : Cardinal.mk (ULift.{u} (Fin D)) ≤ Cardinal.mk K := by
    simpa [Cardinal.mk_uLift, Cardinal.mk_fin] using hcard
  obtain ⟨ξ'⟩ := (Cardinal.le_def (ULift.{u} (Fin D)) K).mp hcard'
  let ξ : Fin D ↪ K := ⟨fun i => ξ' ⟨i⟩, fun i j h => by
    have := ξ'.injective h
    simpa using this⟩
  have hrest := polyMulTensor_restrict_of_inj hn a ha ξ
  have hrk_le : tensorRankObj (polyMulTensor K n a) ≤ D :=
    Nat.sInf_le hrest
  exact le_antisymm hrk_le hrk_ge




open MME GraphTensorCP

/-! ### 1. `bigAdd` inclusions, projections, and tensor decomposition -/

noncomputable def bigAddIncl {K : Type u} [Field K] {d : ℕ} :
    ∀ {m : ℕ} (F : Fin m → TensorObj K d) (r : Fin m) (i : Fin d),
      (F r).V i →ₗ[K] (TensorObj.bigAdd F).V i
  | 0, _, r, _ => Fin.elim0 r
  | 1, F, r, i =>
    { toFun := fun v => cast (congrArg (fun j => (F j).V i) (Fin.eq_zero r)) v
      map_add' := fun x y => by obtain rfl := Fin.eq_zero r; rfl
      map_smul' := fun c x => by obtain rfl := Fin.eq_zero r; rfl }
  | m + 2, F, r, i =>
    Fin.cases (LinearMap.inl K ((F 0).V i) ((TensorObj.bigAdd fun j : Fin (m + 1) => F j.succ).V i))
      (fun r' => (LinearMap.inr K ((F 0).V i)
        ((TensorObj.bigAdd fun j : Fin (m + 1) => F j.succ).V i)).comp
        (bigAddIncl (fun j : Fin (m + 1) => F j.succ) r' i)) r

noncomputable def bigAddProj {K : Type u} [Field K] {d : ℕ} :
    ∀ {m : ℕ} (F : Fin m → TensorObj K d) (r : Fin m) (i : Fin d),
      (TensorObj.bigAdd F).V i →ₗ[K] (F r).V i
  | 0, _, r, _ => Fin.elim0 r
  | 1, F, r, i =>
    { toFun := fun v => cast (congrArg (fun j => (F j).V i) (Fin.eq_zero r).symm) v
      map_add' := fun x y => by obtain rfl := Fin.eq_zero r; rfl
      map_smul' := fun c x => by obtain rfl := Fin.eq_zero r; rfl }
  | m + 2, F, r, i =>
    Fin.cases (LinearMap.fst K ((F 0).V i) ((TensorObj.bigAdd fun j : Fin (m + 1) => F j.succ).V i))
      (fun r' => (bigAddProj (fun j : Fin (m + 1) => F j.succ) r' i).comp
        (LinearMap.snd K ((F 0).V i) ((TensorObj.bigAdd fun j : Fin (m + 1) => F j.succ).V i))) r

lemma bigAddProj_incl {K : Type u} [Field K] {d : ℕ} :
    ∀ {m : ℕ} (F : Fin m → TensorObj K d) (r₁ r₂ : Fin m) (i : Fin d) (v : (F r₁).V i),
      bigAddProj F r₂ i (bigAddIncl F r₁ i v) = if h : r₁ = r₂ then h ▸ v else 0
  | 0, _, r₁, _, _, _ => Fin.elim0 r₁
  | 1, F, r₁, r₂, i, v => by
    obtain rfl := Fin.eq_zero r₁
    obtain rfl := Fin.eq_zero r₂
    rfl
  | m + 2, F, r₁, r₂, i, v => by
    induction r₁ using Fin.cases with
    | zero =>
      induction r₂ using Fin.cases with
      | zero =>
        change (LinearMap.fst K ((F 0).V i) _) ((LinearMap.inl K ((F 0).V i) _) v) = v
        rfl
      | succ r₂' =>
        have hne : (0 : Fin (m + 2)) ≠ r₂'.succ := (Fin.succ_ne_zero r₂').symm
        rw [dif_neg hne]
        change (bigAddProj (fun j => F j.succ) r₂' i)
          ((LinearMap.snd K ((F 0).V i) _) ((LinearMap.inl K ((F 0).V i) _) v)) = 0
        simp
    | succ r₁' =>
      induction r₂ using Fin.cases with
      | zero =>
        have hne : r₁'.succ ≠ 0 := Fin.succ_ne_zero r₁'
        rw [dif_neg hne]
        change (LinearMap.fst K ((F 0).V i) _)
          ((LinearMap.inr K ((F 0).V i) _) (bigAddIncl (fun j => F j.succ) r₁' i v)) = 0
        rfl
      | succ r₂' =>
        have hrec := bigAddProj_incl (fun j : Fin (m + 1) => F j.succ) r₁' r₂' i v
        change (bigAddProj (fun j => F j.succ) r₂' i)
          ((LinearMap.snd K ((F 0).V i) _)
            ((LinearMap.inr K ((F 0).V i) _) (bigAddIncl (fun j => F j.succ) r₁' i v))) = _
        have hsnd : (LinearMap.snd K ((F 0).V i)
            ((TensorObj.bigAdd fun j : Fin (m + 1) => F j.succ).V i))
            ((LinearMap.inr K ((F 0).V i)
              ((TensorObj.bigAdd fun j : Fin (m + 1) => F j.succ).V i))
              (bigAddIncl (fun j => F j.succ) r₁' i v)) =
            bigAddIncl (fun j => F j.succ) r₁' i v := rfl
        rw [hsnd, hrec]
        by_cases h : r₁' = r₂'
        · subst h; simp
        · have hne : r₁'.succ ≠ r₂'.succ := fun h' => h (Fin.succ_injective _ h')
          simp [h, hne]

lemma bigAdd_t_eq {K : Type u} [Field K] {d : ℕ} :
    ∀ {m : ℕ} (F : Fin m → TensorObj K d),
      (TensorObj.bigAdd F).t = ∑ r : Fin m, PiTensorProduct.map (bigAddIncl F r) (F r).t
  | 0, F => by simp; rfl
  | 1, F => by
    rw [Fin.sum_univ_one]
    let idMap : ∀ i, (F 0).V i →ₗ[K] (F 0).V i := fun _ => LinearMap.id
    have hfn : bigAddIncl F 0 = idMap := by
      funext i; ext v; rfl
    change (F 0).t = PiTensorProduct.map (bigAddIncl F 0) (F 0).t
    have hid : PiTensorProduct.map (bigAddIncl F 0) (F 0).t = PiTensorProduct.map idMap (F 0).t := by
      congr 1
    rw [hid, PiTensorProduct.map_id, LinearMap.id_apply]
  | m + 2, F => by
    rw [Fin.sum_univ_succ]
    let t0 : PiTensorProduct K (fun i => (F 0).V i × (TensorObj.bigAdd fun j : Fin (m + 1) => F j.succ).V i) :=
      PiTensorProduct.map (fun i => LinearMap.inl K ((F 0).V i)
        ((TensorObj.bigAdd fun j : Fin (m + 1) => F j.succ).V i)) (F 0).t +
      PiTensorProduct.map (fun i => LinearMap.inr K ((F 0).V i)
        ((TensorObj.bigAdd fun j : Fin (m + 1) => F j.succ).V i))
        (TensorObj.bigAdd fun j : Fin (m + 1) => F j.succ).t
    change t0 = _
    dsimp only [t0]
    congr 1
    rw [bigAdd_t_eq (fun j : Fin (m + 1) => F j.succ), map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    change (PiTensorProduct.map (fun i => LinearMap.inr K ((F 0).V i)
        ((TensorObj.bigAdd fun j : Fin (m + 1) => F j.succ).V i))).comp
        (PiTensorProduct.map (bigAddIncl (fun j : Fin (m + 1) => F j.succ) r)) (F r.succ).t = _
    rw [← PiTensorProduct.map_comp]
    rfl

/-! ### 2. `kron A (diagObj K k D) ≤ bigAdd (fun _ : Fin D => A)` -/

lemma restrict_kron_diagObj_bigAdd {K : Type u} [Field K] {k : ℕ} (D : ℕ)
    (A : TensorObj K k) :
    TensorObj.Restrict (TensorObj.kron A (TensorObj.diagObj K k D))
      (TensorObj.bigAdd fun _ : Fin D => A) := by
  let F : Fin D → TensorObj K k := fun _ => A
  let L : ∀ i : Fin k, (TensorObj.bigAdd F).V i →ₗ[K] (A.V i ⊗[K] (Fin D → K)) :=
    fun i =>
      { toFun := fun x => ∑ r : Fin D, ((bigAddProj F r i x : A.V i)) ⊗ₜ[K] (Pi.single r (1 : K) : Fin D → K)
        map_add' := fun x y => by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [map_add, TensorProduct.add_tmul]
        map_smul' := fun c x => by
          change (∑ r : Fin D, ((bigAddProj (fun _ : Fin D => A) r i (c • x))) ⊗ₜ[K] (Pi.single r (1 : K) : Fin D → K)) =
            c • ∑ r : Fin D, ((bigAddProj (fun _ : Fin D => A) r i x)) ⊗ₜ[K] (Pi.single r (1 : K) : Fin D → K)
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [map_smul, TensorProduct.smul_tmul'] }
  refine ⟨L, ?_⟩
  let tDiag : PiTensorProduct K (fun _ : Fin k => Fin D → K) :=
    ∑ r : Fin D, tprod K (fun _ : Fin k => (Pi.single r (1 : K) : Fin D → K))
  change PiTensorProduct.map L (TensorObj.bigAdd F).t = interchange A.t tDiag
  rw [bigAdd_t_eq F, map_sum]
  dsimp only [tDiag]
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hcomp : ∀ i : Fin k,
      (L i).comp (bigAddIncl F r i) =
        { toFun := fun v => v ⊗ₜ[K] (Pi.single r (1 : K) : Fin D → K)
          map_add' := fun _ _ => TensorProduct.add_tmul _ _ _
          map_smul' := fun _ _ => (TensorProduct.smul_tmul' _ _ _).symm } := fun i => by
    ext v
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, L]
    rw [Finset.sum_eq_single r]
    · rw [bigAddProj_incl F r r i v, dif_pos rfl]
    · intro r' _ hr'
      rw [bigAddProj_incl F r r' i v, dif_neg (Ne.symm hr'), TensorProduct.zero_tmul]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have hinter : ∀ t : PiTensorProduct K A.V,
      PiTensorProduct.map L (PiTensorProduct.map (bigAddIncl F r) t) =
        interchange t (tprod K (fun _ : Fin k => (Pi.single r (1 : K) : Fin D → K))) := fun t => by
    rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    induction t using PiTensorProduct.induction_on with
    | smul_tprod c v =>
      have hinc : interchange (tprod K v) (tprod K (fun _ : Fin k => (Pi.single r (1 : K) : Fin D → K))) =
          tprod K (fun i => v i ⊗ₜ[K] (Pi.single r (1 : K) : Fin D → K)) := by
        simp [interchange, interchangeOuter, interchangeInner]
      rw [map_smul, map_smul, LinearMap.smul_apply, hinc, PiTensorProduct.map_tprod]
      congr 1; congr 1; funext i
      exact LinearMap.congr_fun (hcomp i) (v i)
    | add x y ihx ihy =>
      simp only [map_add, LinearMap.add_apply, ihx, ihy]
  exact hinter A.t

/-! ### 3. Independent subspace projections from `IsAlignedPartialSum` -/

lemma exists_proj_of_iSupIndep {K : Type u} [Field K] {M : ℕ}
    {V : Type u} [AddCommGroup V] [Module K V]
    {W : Fin M → Type u} [∀ h, AddCommGroup (W h)] [∀ h, Module K (W h)]
    (f : ∀ h : Fin M, W h →ₗ[K] V)
    (hinj : ∀ h, Function.Injective (f h))
    (hind : iSupIndep (fun h => LinearMap.range (f h))) :
    ∃ π : ∀ h : Fin M, V →ₗ[K] W h,
      ∀ h₁ h₂ (w : W h₁), π h₂ (f h₁ w) = if h : h₁ = h₂ then h ▸ w else 0 := by
  classical
  let R : Fin M → Submodule K V := fun h => LinearMap.range (f h)
  let S : Submodule K V := ⨆ h, R h
  obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
  let pS : V →ₗ[K] S := S.projectionOnto T hST
  have hpS : ∀ x : S, pS x.1 = x := fun x => S.projectionOnto_apply_left hST x
  have hex_h : ∀ h₀ : Fin M, ∃ π₀ : V →ₗ[K] W h₀,
      ∀ h₁ (w : W h₁), π₀ (f h₁ w) = if h : h₁ = h₀ then h ▸ w else 0 := fun h₀ => by
    let R₀ : Submodule K S := (R h₀).comap S.subtype
    let U₀ : Submodule K V := ⨆ (h : Fin M) (_ : h ≠ h₀), R h
    let U₀S : Submodule K S := U₀.comap S.subtype
    have hdisj : Disjoint R₀ U₀S := by
      rw [disjoint_iff]
      ext ⟨x, hxS⟩
      simp only [Submodule.mem_inf, Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_bot,
        R₀, U₀S]
      constructor
      · rintro ⟨hxR, hxU⟩
        have hdisj_V : Disjoint (R h₀) U₀ := by
          simpa [U₀] using (hind.disjoint_biSup (y := {h₀}ᶜ) (by simp : h₀ ∉ ({h₀}ᶜ : Set (Fin M))))
        have hmem := hdisj_V.le_bot ⟨hxR, hxU⟩
        simpa using hmem
      · rintro h0
        have hx0 : x = 0 := congrArg Subtype.val h0
        subst hx0
        exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
    have hcodisj : Codisjoint R₀ U₀S := by
      rw [codisjoint_iff]
      ext ⟨x, hxS⟩
      simp only [Submodule.mem_top, iff_true]
      have hx_sup : x ∈ R h₀ ⊔ U₀ := by
        have hS_eq : S = R h₀ ⊔ U₀ := by
          dsimp [S, U₀]
          refine le_antisymm ?_ ?_
          · refine iSup_le fun h => ?_
            by_cases hh : h = h₀
            · subst hh; exact le_sup_left
            · exact le_sup_of_le_right (le_iSup₂ (f := fun h _ => R h) h hh)
          · refine sup_le (le_iSup R h₀) (iSup₂_le fun h _ => le_iSup R h)
        rwa [← hS_eq]
      obtain ⟨r, hr, u, hu, hru⟩ := Submodule.mem_sup.mp hx_sup
      have hrS : r ∈ S := (le_iSup R h₀) hr
      have huS : u ∈ S := (iSup₂_le fun h _ => le_iSup R h : U₀ ≤ S) hu
      rw [Submodule.mem_sup]
      refine ⟨⟨r, hrS⟩, hr, ⟨u, huS⟩, hu, Subtype.ext hru⟩
    have hcompl : IsCompl R₀ U₀S := ⟨hdisj, hcodisj⟩
    let q₀ : S →ₗ[K] R₀ := R₀.projectionOnto U₀S hcompl
    let eR : W h₀ ≃ₗ[K] R h₀ := LinearEquiv.ofInjective (f h₀) (hinj h₀)
    let toWh : R₀ →ₗ[K] W h₀ :=
      { toFun := fun ⟨⟨x, _⟩, hx⟩ => eR.symm ⟨x, hx⟩
        map_add' := fun ⟨⟨x, _⟩, hx⟩ ⟨⟨y, _⟩, hy⟩ => eR.symm.map_add ⟨x, hx⟩ ⟨y, hy⟩
        map_smul' := fun c ⟨⟨x, _⟩, hx⟩ => eR.symm.map_smul c ⟨x, hx⟩ }
    refine ⟨toWh.comp (q₀.comp pS), fun h₁ w => ?_⟩
    by_cases h : h₁ = h₀
    · subst h
      have hxS : f h₁ w ∈ S := (le_iSup R h₁) ⟨w, rfl⟩
      have hxR : f h₁ w ∈ R h₁ := ⟨w, rfl⟩
      have hp : pS (f h₁ w) = ⟨f h₁ w, hxS⟩ := hpS ⟨f h₁ w, hxS⟩
      have hq : q₀ ⟨f h₁ w, hxS⟩ = ⟨⟨f h₁ w, hxS⟩, hxR⟩ :=
        R₀.projectionOnto_apply_left hcompl ⟨⟨f h₁ w, hxS⟩, hxR⟩
      simp only [LinearMap.comp_apply, hp, hq, toWh, LinearMap.coe_mk, AddHom.coe_mk]
      have heq : (⟨f h₁ w, hxR⟩ : R h₁) = eR w := rfl
      rw [heq, eR.symm_apply_apply]
      simp
    · have hxS : f h₁ w ∈ S := (le_iSup R h₁) ⟨w, rfl⟩
      have hxU : f h₁ w ∈ U₀ := (le_iSup₂ (f := fun h' _ => R h') h₁ h) ⟨w, rfl⟩
      have hp : pS (f h₁ w) = ⟨f h₁ w, hxS⟩ := hpS ⟨f h₁ w, hxS⟩
      have hq : q₀ ⟨f h₁ w, hxS⟩ = 0 :=
        R₀.projectionOnto_apply_right hcompl ⟨⟨f h₁ w, hxS⟩, hxU⟩
      simp [LinearMap.comp_apply, hp, hq, toWh, h]
  choose π hπ using hex_h
  exact ⟨π, fun h₁ h₂ w => hπ h₂ h₁ w⟩

/-! ### 4. Opaque basis vectors for `edgeTensor` and `polyMulTensor` -/

private def edgeLab {k M : ℕ} (u v : Fin k) (c : Fin M)
    (i j : Fin k) : Fin (edgeDim u v M i j) :=
  if h1 : i = u ∧ j = v then Fin.cast (by simp [edgeDim, h1]) c
  else if h2 : i = v ∧ j = u then Fin.cast (by simp [edgeDim, h2]) c
  else ⟨0, by simp [edgeDim, h1, h2]⟩

private lemma edgeLab_isSymm {k M : ℕ} (u v : Fin k) (c : Fin M) :
    IsSymmLabel (edgeLab u v c) := by
  intro i j
  dsimp [edgeLab]
  by_cases h1 : i = u ∧ j = v
  · rcases h1 with ⟨rfl, rfl⟩
    by_cases huv : i = j <;> simp [huv]
  · by_cases h2 : i = v ∧ j = u
    · rcases h2 with ⟨rfl, rfl⟩
      by_cases huv : j = i <;> simp [huv]
    · have h1' : ¬ (j = u ∧ i = v) := fun h => h2 ⟨h.2, h.1⟩
      have h2' : ¬ (j = v ∧ i = u) := fun h => h1 ⟨h.2, h.1⟩
      simp [h1, h2, h1', h2']

private noncomputable def eEdge {K : Type u} [Field K] {k M : ℕ} (u v : Fin k) (c : Fin M)
    (d : Fin k) : (edgeTensor K u v M).V d :=
  Pi.single (edgeLab u v c d) (1 : K)

private lemma edgeLab_eq_of_ne {k M : ℕ} {u v d : Fin k} (hdu : d ≠ u) (hdv : d ≠ v)
    (c₁ c₂ : Fin M) : edgeLab u v c₁ d = edgeLab u v c₂ d := by
  funext j; ext; dsimp [edgeLab]
  split_ifs with h1 h2
  · exact absurd h1.1 hdu
  · exact absurd h2.1 hdv
  · rfl

private lemma eEdge_eq_of_ne {K : Type u} [Field K] {k M : ℕ} {u v d : Fin k}
    (hdu : d ≠ u) (hdv : d ≠ v) (c₁ c₂ : Fin M) :
    eEdge (K := K) u v c₁ d = eEdge (K := K) u v c₂ d := by
  dsimp only [eEdge]
  rw [edgeLab_eq_of_ne hdu hdv c₁ c₂]

lemma edgeTensor_t_eq {K : Type u} [Field K] {k M : ℕ} (u v : Fin k) (huv : u ≠ v) :
    (edgeTensor K u v M).t = ∑ c : Fin M, tprod K (eEdge (K := K) u v c) := by
  classical
  dsimp only [edgeTensor, wt]
  let emb : Fin M ↪ ((i : Fin k) → (j : Fin k) → Fin (edgeDim u v M i j)) :=
    ⟨edgeLab u v, fun c₁ c₂ h => by
      have hval := congrArg Fin.val (congrFun (congrFun h u) v)
      dsimp [edgeLab] at hval
      rw [dif_pos ⟨rfl, rfl⟩, dif_pos ⟨rfl, rfl⟩] at hval
      exact Fin.ext hval⟩
  have hfilt : Finset.univ.filter
      (fun lab : (i : Fin k) → (j : Fin k) → Fin (edgeDim u v M i j) => IsSymmLabel lab) =
      Finset.univ.map emb := by
    ext lab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hsymm
      let c : Fin M := Fin.cast (by simp [edgeDim, huv]) (lab u v)
      refine ⟨c, ?_⟩
      funext i j
      ext
      by_cases h1 : i = u ∧ j = v
      · have hlhs : (emb c i j).1 = c.1 := by
          change (edgeLab u v c i j).1 = c.1; dsimp only [edgeLab]; rw [dif_pos h1]; rfl
        have hrhs : (lab i j).1 = (lab u v).1 := by cases h1.1; cases h1.2; rfl
        rw [hlhs, hrhs]; rfl
      · by_cases h2 : i = v ∧ j = u
        · have hlhs : (emb c i j).1 = c.1 := by
            change (edgeLab u v c i j).1 = c.1; dsimp only [edgeLab]; rw [dif_neg h1, dif_pos h2]; rfl
          have hrhs : (lab i j).1 = (lab v u).1 := by cases h2.1; cases h2.2; rfl
          rw [hlhs, hrhs, ← hsymm u v]; rfl
        · have hdim : edgeDim u v M i j = 1 := by simp [edgeDim, h1, h2]
          have hA := (emb c i j).2
          have hB := (lab i j).2
          omega
    · rintro ⟨c, rfl⟩
      exact edgeLab_isSymm u v c
  rw [hfilt, Finset.sum_map]
  rfl

private noncomputable def ePoly {K : Type u} [Field K] {k M : ℕ}
    (idx : Fin (k - 1) → Fin M) (d : Fin k) :
    (polyMulTensor K k (fun _ : Fin (k - 1) => M)).V d :=
  Pi.single (polyIdx (fun _ : Fin (k - 1) => M) idx d) (1 : K)

private lemma ePoly_apply {K : Type u} [Field K] {k M : ℕ}
    (idx : Fin (k - 1) → Fin M) (d : Fin k)
    (j : Fin (polyDims (fun _ : Fin (k - 1) => M) d)) :
    ePoly (K := K) idx d j =
      if j = polyIdx (fun _ : Fin (k - 1) => M) idx d then 1 else 0 := by
  dsimp only [ePoly]
  rw [Pi.single_apply, eq_comm]

/-! ### 5. Weight degeneration helper `coeff` for sums of `Finsupp.single` -/

private lemma piTensorProduct_map_antidiagonal_sum_single {K : Type u} [Field K]
    {k : ℕ} {V W : Fin k → Type u}
    [∀ d, AddCommGroup (V d)] [∀ d, Module K (V d)]
    [∀ d, AddCommGroup (W d)] [∀ d, Module K (W d)]
    (I : Fin k → Type*) [∀ d, Fintype (I d)] [∀ d, DecidableEq (I d)]
    (w : ∀ d, I d → ℕ) (L : ∀ d, I d → (V d →ₗ[K] W d))
    (deg : ℕ) (v : ∀ d, V d) :
    (Finset.Nat.antidiagonalTuple k deg).sum (fun j =>
      PiTensorProduct.map (fun d => (∑ s : I d, Finsupp.single (w d s) (L d s)) (j d))
        (tprod K v)) =
    ∑ s : (∀ d : Fin k, I d),
      if ∑ d, w d (s d) = deg then tprod K (fun d => L d (s d) (v d)) else 0 := by
  have hexp : ∀ j : Fin k → ℕ,
      (fun d => (∑ s : I d, Finsupp.single (w d s) (L d s)) (j d)) =
      fun d => ∑ s : I d, if w d s = j d then L d s else 0 := fun j => by
    funext d
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply]
  have hterm : ∀ j ∈ Finset.Nat.antidiagonalTuple k deg,
      PiTensorProduct.map (fun d => (∑ s : I d, Finsupp.single (w d s) (L d s)) (j d)) (tprod K v) =
      ∑ s : (∀ d : Fin k, I d),
        if (∀ d, w d (s d) = j d) then tprod K (fun d => L d (s d) (v d)) else 0 := fun j _ => by
    rw [hexp j, PiTensorProduct.map_tprod]
    have harg : (fun d => (∑ s : I d, if w d s = j d then L d s else 0) (v d)) =
        fun d => ∑ s : I d, if w d s = j d then L d s (v d) else 0 := by
      funext d
      rw [LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs <;> simp
    rw [harg, MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hall : ∀ d, w d (s d) = j d
    · rw [if_pos hall]
      congr 1; funext d; exact if_pos (hall d)
    · rw [if_neg hall]
      push Not at hall
      obtain ⟨d₀, hd₀⟩ := hall
      exact (PiTensorProduct.tprod K).map_coord_zero d₀ (if_neg hd₀)
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hsum : ∑ d, w d (s d) = deg
  · rw [if_pos hsum]
    have hmem : (fun d => w d (s d)) ∈ Finset.Nat.antidiagonalTuple k deg :=
      Finset.Nat.mem_antidiagonalTuple.mpr hsum
    rw [← Finset.sum_subset (s₁ := {fun d => w d (s d)}) (Finset.singleton_subset_iff.mpr hmem)]
    · rw [Finset.sum_singleton, if_pos (fun _ => rfl)]
    · intro j _ hj
      rw [Finset.mem_singleton] at hj
      rw [if_neg (fun h => hj (funext fun d => (h d).symm))]
  · rw [if_neg hsum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [if_neg]
    intro h
    apply hsum
    have heq : (fun d => w d (s d)) = j := funext h
    rw [heq]
    exact Finset.Nat.mem_antidiagonalTuple.mp hj

/-! ### 6. Simultaneous Separation (`Supplement.theorem_3_4`) -/

private lemma degeneratesOfOrder_refl {K : Type u} [Field K] {d : ℕ} (X : TensorObj K d) :
    DegeneratesOfOrder X X 0 := by
  refine ⟨PolyFamily.ofRestrict (fun _ => LinearMap.id), fun k hk => by omega, ?_⟩
  change (Finset.Nat.antidiagonalTuple d 0).sum
    (fun j => PiTensorProduct.map (fun i => (Finsupp.single 0 (LinearMap.id : X.V i →ₗ[K] X.V i)) (j i)) X.t) = X.t
  have h0 : Finset.Nat.antidiagonalTuple d 0 = {fun _ => 0} := by
    ext j
    simp only [Finset.Nat.mem_antidiagonalTuple, Finset.mem_singleton, funext_iff]
    constructor
    · intro hj i
      have := Finset.single_le_sum (fun m _ => Nat.zero_le (j m)) (Finset.mem_univ i)
      omega
    · intro hj; simp [hj]
  rw [h0, Finset.sum_singleton]
  simp only [Finsupp.single_eq_same]
  rw [PiTensorProduct.map_id, LinearMap.id_apply]

private lemma separation_polyMul {K : Type u} [Field K] {k M : ℕ} (hk : 2 ≤ k) (hM : 1 ≤ M)
    (A : TensorObj K k) (B : Fin M → TensorObj K k) (hAB : IsAlignedPartialSum A B) :
    Degenerates
      (TensorObj.bigAdd fun h : Fin M =>
        TensorObj.kron (B h) (edgeTensor K ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩ M))
      (TensorObj.kron A (polyMulTensor K k (fun _ : Fin (k - 1) => M))) := by
  let u : Fin k := ⟨k - 2, by omega⟩
  let v : Fin k := ⟨k - 1, by omega⟩
  have huv : u ≠ v := fun h => by
    have := congrArg Fin.val h; dsimp [u, v] at this; omega
  let auxDims : Fin (k - 1) → ℕ := fun _ => M
  let C := polyMulTensor K k auxDims
  let D : ℕ := 1 + (k - 1) * (M - 1)
  let F_Y : Fin M → TensorObj K k := fun h => TensorObj.kron (B h) (edgeTensor K u v M)
  let Y : TensorObj K k := TensorObj.bigAdd F_Y
  obtain ⟨f, hbij, hinj_ind, hAt⟩ := hAB
  let π_sh : ∀ (h : Fin M) (d : Fin k), d.1 < k - 2 → (A.V d →ₗ[K] (B h).V d) := fun h d hd =>
    (LinearEquiv.ofBijective (f h d) (hbij h d hd)).symm.toLinearMap
  have hπ_sh : ∀ (h : Fin M) (d : Fin k) (hd : d.1 < k - 2) (b : (B h).V d),
      π_sh h d hd (f h d b) = b := fun h d hd b =>
    (LinearEquiv.ofBijective (f h d) (hbij h d hd)).symm_apply_apply b
  obtain ⟨π_u, hπ_u⟩ := exists_proj_of_iSupIndep (fun h => f h u)
    (hinj_ind u (by dsimp [u]; omega)).1 (hinj_ind u (by dsimp [u]; omega)).2
  obtain ⟨π_v, hπ_v⟩ := exists_proj_of_iSupIndep (fun h => f h v)
    (hinj_ind v (by dsimp [v]; omega)).1 (hinj_ind v (by dsimp [v]; omega)).2
  let K_v : ℕ := 2 * (M - 1) * (D - 1)
  let z0 : Fin M := ⟨0, hM⟩
  have hC_dim_lt : ∀ {d : Fin k}, d.1 < k - 1 → polyDims auxDims d = M := fun {d} hd => by
    simp [polyDims, hd, auxDims]
  have hC_dim_v : polyDims auxDims v = D := by
    have hnot : ¬ v.1 < k - 1 := by dsimp [v]; exact Nat.lt_irrefl _
    simp [polyDims, hnot, auxDims, D]
  let evalProj : ∀ (d : Fin k) (j : Fin (polyDims auxDims d)), C.V d →ₗ[K] K :=
    fun d j =>
      { toFun := fun vC => vC j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  let mkModeMap : ∀ (h : Fin M) (d : Fin k) (j : Fin (polyDims auxDims d))
      (π : A.V d →ₗ[K] (B h).V d) (e : (edgeTensor K u v M).V d),
      (A.V d ⊗[K] C.V d) →ₗ[K] Y.V d := fun h d j π e =>
    let toF : (B h).V d →ₗ[K] Y.V d :=
      (bigAddIncl F_Y h d).comp
        ((TensorProduct.mk K ((B h).V d) ((edgeTensor K u v M).V d)).flip e)
    toF.comp ((TensorProduct.rid K ((B h).V d)).toLinearMap.comp
      (TensorProduct.map π (evalProj d j)))
  have hmkModeMap_tmul : ∀ (h : Fin M) (d : Fin k) (j : Fin (polyDims auxDims d))
      (π : A.V d →ₗ[K] (B h).V d) (e : (edgeTensor K u v M).V d)
      (a : A.V d) (vC : C.V d),
      mkModeMap h d j π e (a ⊗ₜ[K] vC) =
        vC j • bigAddIncl F_Y h d ((π a) ⊗ₜ[K] e) := fun h d j π e a vC => by
    simp [mkModeMap, TensorProduct.map_tmul, evalProj]; rfl
  let w : ∀ _ : Fin k, Fin M × Fin M → ℕ := fun d p =>
    if _ : d.1 < k - 2 then p.1.1 ^ 2
    else if _ : d = u then 2 * p.1.1 * p.2.1 + (k - 2) * p.1.1 ^ 2
    else K_v - 2 * p.1.1 * ((k - 2) * p.1.1 + p.2.1)
  let L : ∀ d : Fin k, Fin M × Fin M → ((TensorObj.kron A C).V d →ₗ[K] Y.V d) := fun d p =>
    if hd : d.1 < k - 2 then
      if _ : p.2 = z0 then
        mkModeMap p.1 d (Fin.cast (hC_dim_lt (by omega)).symm p.1) (π_sh p.1 d hd)
          (eEdge u v z0 d)
      else 0
    else if hdu : d = u then
      hdu ▸ mkModeMap p.1 u (Fin.cast (hC_dim_lt (by dsimp [u]; omega)).symm p.2) (π_u p.1)
        (eEdge u v p.2 u)
    else
      have hdv : d = v := by
        ext; have := d.2; have h1 : d.1 ≠ k - 2 := fun h' => hdu (Fin.ext h'); dsimp [v]; omega
      have hbd : (k - 2) * p.1.1 + p.2.1 < D := by
        have h1 : p.1.1 ≤ M - 1 := Nat.le_sub_one_of_lt p.1.2
        have h2 : p.2.1 ≤ M - 1 := Nat.le_sub_one_of_lt p.2.2
        have hmul : (k - 2) * p.1.1 ≤ (k - 2) * (M - 1) := Nat.mul_le_mul_left _ h1
        have hk1 : (k - 1) * (M - 1) = (k - 2) * (M - 1) + (M - 1) := by
          rw [show k - 1 = (k - 2) + 1 by omega, add_mul, one_mul]
        dsimp [D]; omega
      hdv ▸ mkModeMap p.1 v (Fin.cast hC_dim_v.symm ⟨(k - 2) * p.1.1 + p.2.1, hbd⟩) (π_v p.1)
        (eEdge u v p.2 v)
  let Φ : PolyFamily Y (TensorObj.kron A C) :=
    { A := fun d => ∑ p : Fin M × Fin M, Finsupp.single (w d p) (L d p) }
  let φ_A (d : Fin k) (m : ℕ) : (A.V d ⊗[K] C.V d) →ₗ[K] Y.V d := Φ.A d m
  have hterm_calc : ∀ (deg : ℕ) (hdeg_le : deg ≤ K_v) (h₀ : Fin M) (b : ∀ d : Fin k, (B h₀).V d)
      (idx : Fin (k - 1) → Fin M),
      (Finset.Nat.antidiagonalTuple k deg).sum (fun j =>
        PiTensorProduct.map (fun d => φ_A d (j d))
          (tprod K (fun d => (f h₀ d (b d)) ⊗ₜ[K] (ePoly (K := K) idx d)))) =
      if deg = K_v ∧ (∀ d : Fin (k - 2), idx ⟨d.1, by omega⟩ = h₀) then
        tprod K (fun d => bigAddIncl F_Y h₀ d
          (b d ⊗ₜ[K] eEdge u v (idx ⟨k - 2, by omega⟩) d))
      else 0 := by
    intro deg hdeg_le h₀ b idx
    have hsum_single := piTensorProduct_map_antidiagonal_sum_single (K := K)
      (fun _ => Fin M × Fin M) w L deg
      (fun d => (f h₀ d (b d)) ⊗ₜ[K] (ePoly (K := K) idx d))
    change (Finset.Nat.antidiagonalTuple k deg).sum (fun j =>
      PiTensorProduct.map (fun d => (∑ p : Fin M × Fin M, Finsupp.single (w d p) (L d p)) (j d))
        (tprod K _)) = _
    rw [hsum_single]
    have hL_sh_zero : ∀ (d : Fin k) (hd : d.1 < k - 2) (p : Fin M × Fin M),
        p ≠ (idx ⟨d.1, by omega⟩, z0) →
        L d p ((f h₀ d (b d)) ⊗ₜ[K] (ePoly (K := K) idx d)) = 0 := fun d hd p hp => by
      dsimp only [L]
      rw [dif_pos hd]
      by_cases hp2 : p.2 = z0
      · simp only [hp2, ↓reduceDIte]
        erw [hmkModeMap_tmul]
        have hp1 : p.1 ≠ idx ⟨d.1, by omega⟩ := fun h => hp (Prod.ext h hp2)
        have hne_cast : Fin.cast (hC_dim_lt (by omega)).symm p.1 ≠ polyIdx auxDims idx d := by
          intro h; apply hp1; ext
          have := congrArg Fin.val h
          dsimp [polyIdx] at this
          rw [dif_pos (by omega : d.1 < k - 1)] at this
          exact this
        rw [ePoly_apply, if_neg hne_cast, zero_smul]
      · simp only [hp2, ↓reduceDIte]; rfl
    have hL_u_zero : ∀ (p : Fin M × Fin M),
        p ≠ (h₀, idx ⟨k - 2, by omega⟩) →
        L u p ((f h₀ u (b u)) ⊗ₜ[K] (ePoly (K := K) idx u)) = 0 := fun p hp => by
      have hnot : ¬ u.1 < k - 2 := by dsimp [u]; omega
      dsimp only [L]
      simp only [hnot, ↓reduceDIte]
      erw [hmkModeMap_tmul]
      by_cases hp1 : p.1 = h₀
      · have hp2 : p.2 ≠ idx ⟨k - 2, by omega⟩ := fun h => hp (Prod.ext hp1 h)
        have hne_cast : Fin.cast (hC_dim_lt (by dsimp [u]; omega)).symm p.2 ≠ polyIdx auxDims idx u := by
          intro h; apply hp2; ext
          have := congrArg Fin.val h
          dsimp [polyIdx, u] at this
          rw [dif_pos (by omega : k - 2 < k - 1)] at this
          exact this
        rw [ePoly_apply, if_neg hne_cast, zero_smul]
      · rw [hπ_u h₀ p.1 (b u), dif_neg (Ne.symm hp1)]; erw [TensorProduct.zero_tmul, map_zero, smul_zero]
    have hL_v_zero : ∀ (p : Fin M × Fin M),
        ¬ (p.1 = h₀ ∧ (k - 2) * h₀.1 + p.2.1 = ∑ m : Fin (k - 1), (idx m).1) →
        L v p ((f h₀ v (b v)) ⊗ₜ[K] (ePoly (K := K) idx v)) = 0 := fun p hp => by
      have hnot : ¬ v.1 < k - 2 := by dsimp [v]; omega
      have hvu : v ≠ u := huv.symm
      dsimp only [L]
      simp only [hnot, hvu, ↓reduceDIte]
      change (mkModeMap p.1 v _ (π_v p.1) _) _ = 0
      rw [hmkModeMap_tmul]
      by_cases hp1 : p.1 = h₀
      · have hp2 : (k - 2) * h₀.1 + p.2.1 ≠ ∑ m : Fin (k - 1), (idx m).1 := fun h => hp ⟨hp1, h⟩
        have hbd : (k - 2) * p.1.1 + p.2.1 < D := by
          have h1 : p.1.1 ≤ M - 1 := Nat.le_sub_one_of_lt p.1.2
          have h2 : p.2.1 ≤ M - 1 := Nat.le_sub_one_of_lt p.2.2
          have hmul : (k - 2) * p.1.1 ≤ (k - 2) * (M - 1) := Nat.mul_le_mul_left _ h1
          have hk1 : (k - 1) * (M - 1) = (k - 2) * (M - 1) + (M - 1) := by
            rw [show k - 1 = (k - 2) + 1 by omega, add_mul, one_mul]
          dsimp [D]; omega
        have hne_cast : Fin.cast hC_dim_v.symm ⟨(k - 2) * p.1.1 + p.2.1, hbd⟩ ≠ polyIdx auxDims idx v := by
          intro h; apply hp2
          have := congrArg Fin.val h
          dsimp [polyIdx, v] at this
          rw [dif_neg (Nat.lt_irrefl _)] at this
          rw [← hp1]; exact this
        rw [ePoly_apply, if_neg hne_cast, zero_smul]
      · rw [hπ_v h₀ p.1 (b v), dif_neg (Ne.symm hp1)]; erw [TensorProduct.zero_tmul, map_zero, smul_zero]
    have hs_zero : ∀ s : (Fin k → Fin M × Fin M),
        (¬ (∀ (d : Fin k) (hd : d.1 < k - 2), s d = (idx ⟨d.1, by omega⟩, z0)) ∨
         s u ≠ (h₀, idx ⟨k - 2, by omega⟩) ∨
         ¬ ((s v).1 = h₀ ∧ (k - 2) * h₀.1 + (s v).2.1 = ∑ m : Fin (k - 1), (idx m).1)) →
        tprod K (fun d => L d (s d) ((f h₀ d (b d)) ⊗ₜ[K] (ePoly (K := K) idx d))) = 0 := by
      intro s hs
      rcases hs with h1 | h2 | h3
      · push Not at h1
        obtain ⟨d, hd, hne⟩ := h1
        exact (PiTensorProduct.tprod K).map_coord_zero d (hL_sh_zero d hd (s d) hne)
      · exact (PiTensorProduct.tprod K).map_coord_zero u (hL_u_zero (s u) h2)
      · exact (PiTensorProduct.tprod K).map_coord_zero v (hL_v_zero (s v) h3)
    let shEmb : Fin (k - 2) ↪ Fin k := ⟨fun m => ⟨m.1, by omega⟩,
      fun m₁ m₂ h => Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)⟩
    have huniv_split : (Finset.univ : Finset (Fin k)) =
        insert u (insert v (Finset.univ.map shEmb)) := by
      ext d
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and, true_iff]
      by_cases hlt : d.1 < k - 2
      · exact .inr (.inr ⟨⟨d.1, hlt⟩, Fin.ext rfl⟩)
      · rcases eq_or_lt_of_le (Nat.not_lt.mp hlt) with heq | hgt
        · exact .inl (Fin.ext (by dsimp [u]; omega))
        · exact .inr (.inl (Fin.ext (by have := d.2; dsimp [v]; omega)))
    have hu_not : u ∉ insert v (Finset.univ.map shEmb) := by
      simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and, not_or]
      refine ⟨huv, ?_⟩
      rintro ⟨m, hm⟩
      have : m.1 = k - 2 := congrArg (Fin.val : Fin k → ℕ) hm
      omega
    have hv_not : v ∉ Finset.univ.map shEmb := by
      simp only [Finset.mem_map, Finset.mem_univ, true_and]
      rintro ⟨m, hm⟩
      have : m.1 = k - 1 := congrArg (Fin.val : Fin k → ℕ) hm
      omega
    have hw_calc : ∀ s : (Fin k → Fin M × Fin M),
        (∀ (d : Fin k) (hd : d.1 < k - 2), s d = (idx ⟨d.1, by omega⟩, z0)) →
        s u = (h₀, idx ⟨k - 2, by omega⟩) →
        ((s v).1 = h₀ ∧ (k - 2) * h₀.1 + (s v).2.1 = ∑ m : Fin (k - 1), (idx m).1) →
        (∑ d : Fin k, w d (s d) : ℤ) =
          (K_v : ℤ) + ∑ m : Fin (k - 2), (((idx ⟨m.1, by omega⟩).1 : ℤ) - (h₀.1 : ℤ)) ^ 2 := by
      intro s hs_sh hs_u ⟨hsv1, hsv2⟩
      rw [huniv_split, Finset.sum_insert hu_not, Finset.sum_insert hv_not, Finset.sum_map]
      have hwu : w u (s u) = 2 * h₀.1 * (idx ⟨k - 2, by omega⟩).1 + (k - 2) * h₀.1 ^ 2 := by
        have hnot : ¬ u.1 < k - 2 := by dsimp [u]; omega
        simp only [w, hnot, ↓reduceDIte, hs_u]
      have hwv : w v (s v) = K_v - 2 * h₀.1 * ((k - 2) * h₀.1 + (s v).2.1) := by
        have hnot : ¬ v.1 < k - 2 := by dsimp [v]; omega
        have hvu : v ≠ u := huv.symm
        simp only [w, hnot, hvu, ↓reduceDIte, hsv1]
      have hwsh : ∀ m : Fin (k - 2), w (shEmb m) (s (shEmb m)) = (idx ⟨m.1, by omega⟩).1 ^ 2 := fun m => by
        simp only [w, show (shEmb m).1 < k - 2 from m.2, ↓reduceDIte, hs_sh (shEmb m) m.2]
        rfl
      have hle_Kv : 2 * h₀.1 * ((k - 2) * h₀.1 + (s v).2.1) ≤ K_v := by
        have h1 : h₀.1 ≤ M - 1 := Nat.le_sub_one_of_lt h₀.2
        have h2 : (s v).2.1 ≤ M - 1 := Nat.le_sub_one_of_lt (s v).2.2
        have hmul1 : (k - 2) * h₀.1 + (s v).2.1 ≤ D - 1 := by
          have hmul : (k - 2) * h₀.1 ≤ (k - 2) * (M - 1) := Nat.mul_le_mul_left _ h1
          have hk1 : (k - 1) * (M - 1) = (k - 2) * (M - 1) + (M - 1) := by
            rw [show k - 1 = (k - 2) + 1 by omega, add_mul, one_mul]
          dsimp [D]; omega
        dsimp [K_v]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) hmul1
      have hsum_k1 : ∑ m : Fin (k - 1), (idx m).1 =
          (∑ m : Fin (k - 2), (idx ⟨m.1, by omega⟩).1) + (idx ⟨k - 2, by omega⟩).1 := by
        have hk1 : (k - 2) + 1 = k - 1 := by omega
        let e : Fin ((k - 2) + 1) ≃ Fin (k - 1) := finCongr hk1
        rw [← e.sum_comp, Fin.sum_univ_castSucc]
        rfl
      simp_rw [hwsh]
      rw [hwu, hwv]
      push_cast [Nat.cast_sub hle_Kv]
      have hsv2Z : ((k - 2 : ℕ) : ℤ) * (h₀.1 : ℤ) + ((s v).2.1 : ℤ) =
          (∑ m : Fin (k - 2), ((idx ⟨m.1, by omega⟩).1 : ℤ)) + ((idx ⟨k - 2, by omega⟩).1 : ℤ) := by
        have := congrArg (Nat.cast (R := ℤ)) (hsv2.trans hsum_k1)
        push_cast at this
        exact this
      rw [hsv2Z]
      have hsq : ∑ m : Fin (k - 2), (((idx ⟨m.1, by omega⟩).1 : ℤ) - (h₀.1 : ℤ)) ^ 2 =
          (∑ m : Fin (k - 2), ((idx ⟨m.1, by omega⟩).1 : ℤ) ^ 2) -
            2 * (h₀.1 : ℤ) * (∑ m : Fin (k - 2), ((idx ⟨m.1, by omega⟩).1 : ℤ)) +
            ((k - 2 : ℕ) : ℤ) * (h₀.1 : ℤ) ^ 2 := by
        have hexp : ∀ m : Fin (k - 2), (((idx ⟨m.1, by omega⟩).1 : ℤ) - (h₀.1 : ℤ)) ^ 2 =
            ((idx ⟨m.1, by omega⟩).1 : ℤ) ^ 2 -
              2 * (h₀.1 : ℤ) * ((idx ⟨m.1, by omega⟩).1 : ℤ) + (h₀.1 : ℤ) ^ 2 :=
          fun _ => by ring
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        ring
      rw [hsq]
      ring
    by_cases hcond : deg = K_v ∧ ∀ d : Fin (k - 2), idx ⟨d.1, by omega⟩ = h₀
    · rw [if_pos hcond]
      rcases hcond with ⟨rfl, hidx⟩
      let sStar : Fin k → Fin M × Fin M := fun d =>
        if _ : d.1 < k - 2 then (h₀, z0) else (h₀, idx ⟨k - 2, by omega⟩)
      have hsStar_valid :
          (∀ (d : Fin k) (hd : d.1 < k - 2), sStar d = (idx ⟨d.1, by omega⟩, z0)) ∧
          sStar u = (h₀, idx ⟨k - 2, by omega⟩) ∧
          ((sStar v).1 = h₀ ∧ (k - 2) * h₀.1 + (sStar v).2.1 = ∑ m : Fin (k - 1), (idx m).1) := by
        refine ⟨fun d hd => by simp [sStar, hd, hidx ⟨d.1, hd⟩],
          by simp [sStar, show ¬ u.1 < k - 2 by dsimp [u]; omega], ?_⟩
        have hnotv : ¬ v.1 < k - 2 := by dsimp [v]; omega
        simp only [sStar, dif_neg hnotv, true_and]
        have hk1 : (k - 2) + 1 = k - 1 := by omega
        let e : Fin ((k - 2) + 1) ≃ Fin (k - 1) := finCongr hk1
        rw [← e.sum_comp, Fin.sum_univ_castSucc]
        have hsh_sum : ∑ x : Fin (k - 2), (idx (e x.castSucc)).1 = (k - 2) * h₀.1 := by
          have : ∀ x : Fin (k - 2), (idx (e x.castSucc)).1 = h₀.1 := fun x =>
            congrArg Fin.val (hidx x)
          simp_rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        rw [hsh_sum]
        rfl
      have hsStar_w : ∑ d : Fin k, w d (sStar d) = K_v := by
        have hZ := hw_calc sStar hsStar_valid.1 hsStar_valid.2.1 hsStar_valid.2.2
        have h0 : ∑ m : Fin (k - 2), (((idx ⟨m.1, by omega⟩).1 : ℤ) - (h₀.1 : ℤ)) ^ 2 = 0 :=
          Finset.sum_eq_zero fun m _ => by rw [hidx m, sub_self, sq]; ring
        rw [h0, add_zero] at hZ
        exact_mod_cast hZ
      rw [← Finset.sum_subset (s₁ := {sStar}) (Finset.singleton_subset_iff.mpr (Finset.mem_univ sStar))]
      · rw [Finset.sum_singleton, if_pos hsStar_w]
        congr 1; funext d
        by_cases hd : d.1 < k - 2
        · have hs_eq : sStar d = (h₀, z0) := dif_pos hd
          simp only [L, hd, ↓reduceDIte, hs_eq]
          erw [hmkModeMap_tmul]
          have hidx_d : polyIdx auxDims idx d = Fin.cast (hC_dim_lt (by omega)).symm h₀ := by
            ext; dsimp [polyIdx]; rw [dif_pos (by omega : d.1 < k - 1)]
            exact congrArg Fin.val (hidx ⟨d.1, hd⟩)
          rw [ePoly_apply, if_pos hidx_d.symm, one_smul, hπ_sh h₀ d hd (b d)]
          have hdu : d ≠ u := fun h => by
            have := congrArg (Fin.val : Fin k → ℕ) h; dsimp [u] at this; omega
          have hdv : d ≠ v := fun h => by
            have := congrArg (Fin.val : Fin k → ℕ) h; dsimp [v] at this; omega
          rw [eEdge_eq_of_ne hdu hdv z0 (idx ⟨k - 2, by omega⟩)]
        · rcases eq_or_lt_of_le (Nat.not_lt.mp hd) with hdu_val | hdv_val
          · have hdu : d = u := Fin.ext (by dsimp [u]; omega)
            subst hdu
            have hs_eq : sStar u = (h₀, idx ⟨k - 2, by omega⟩) := dif_neg hd
            simp only [L, hd, ↓reduceDIte, hs_eq]
            erw [hmkModeMap_tmul]
            have hidx_u : polyIdx auxDims idx u =
                Fin.cast (hC_dim_lt (by dsimp [u]; omega)).symm (idx ⟨k - 2, by omega⟩) := by
              ext; dsimp [polyIdx, u]; rw [dif_pos (by omega : k - 2 < k - 1)]
            rw [ePoly_apply, if_pos hidx_u.symm, one_smul, hπ_u h₀ h₀ (b u), dif_pos rfl]
          · have hdv : d = v := Fin.ext (by have := d.2; dsimp [v]; omega)
            subst hdv
            have hs_eq : sStar v = (h₀, idx ⟨k - 2, by omega⟩) := dif_neg hd
            have hvu : v ≠ u := huv.symm
            simp only [L, hd, hvu, ↓reduceDIte, hs_eq]
            change (mkModeMap h₀ v _ (π_v h₀) _) _ = _
            rw [hmkModeMap_tmul]
            have hbd_v : (k - 2) * h₀.1 + (idx ⟨k - 2, by omega⟩).1 < D := by
              have h1 : h₀.1 ≤ M - 1 := Nat.le_sub_one_of_lt h₀.2
              have h2 : (idx ⟨k - 2, by omega⟩).1 ≤ M - 1 :=
                Nat.le_sub_one_of_lt (idx ⟨k - 2, by omega⟩).2
              have hmul : (k - 2) * h₀.1 ≤ (k - 2) * (M - 1) := Nat.mul_le_mul_left _ h1
              have hk1 : (k - 1) * (M - 1) = (k - 2) * (M - 1) + (M - 1) := by
                rw [show k - 1 = (k - 2) + 1 by omega, add_mul, one_mul]
              dsimp [D]; omega
            have hidx_v : polyIdx auxDims idx v =
                Fin.cast hC_dim_v.symm ⟨(k - 2) * h₀.1 + (idx ⟨k - 2, by omega⟩).1, hbd_v⟩ := by
              ext
              dsimp [polyIdx, v]
              rw [dif_neg (Nat.lt_irrefl _)]
              exact hsStar_valid.2.2.2.symm.trans (by simp [hs_eq])
            rw [ePoly_apply, if_pos hidx_v.symm, one_smul, hπ_v h₀ h₀ (b v), dif_pos rfl]
      · intro s _ hs_ne
        rw [Finset.mem_singleton] at hs_ne
        by_cases hs_valid :
            (∀ (d : Fin k) (hd : d.1 < k - 2), s d = (idx ⟨d.1, by omega⟩, z0)) ∧
            s u = (h₀, idx ⟨k - 2, by omega⟩) ∧
            ((s v).1 = h₀ ∧ (k - 2) * h₀.1 + (s v).2.1 = ∑ m : Fin (k - 1), (idx m).1)
        · exfalso; apply hs_ne; funext d
          by_cases hd : d.1 < k - 2
          · rw [hs_valid.1 d hd, hidx ⟨d.1, hd⟩]; simp [sStar, hd]
          · rcases eq_or_lt_of_le (Nat.not_lt.mp hd) with hdu_val | hdv_val
            · have hdu : d = u := Fin.ext (by dsimp [u]; omega)
              subst hdu; rw [hs_valid.2.1]; simp [sStar, hd]
            · have hdv : d = v := Fin.ext (by have := d.2; dsimp [v]; omega)
              subst hdv
              have hsv2 : (s v).2 = idx ⟨k - 2, by omega⟩ := by
                ext
                have h1 := hs_valid.2.2.2.trans hsStar_valid.2.2.2.symm
                have h2 : (sStar v).2.1 = (idx ⟨k - 2, by omega⟩).1 := by simp [sStar, hd]
                omega
              have hsv_eq : s v = (h₀, idx ⟨k - 2, by omega⟩) := Prod.ext hs_valid.2.2.1 hsv2
              rw [hsv_eq]; simp [sStar, hd]
        · by_cases hsum : ∑ d, w d (s d) = K_v
          · rw [if_pos hsum]
            exact hs_zero s (by tauto)
          · rw [if_neg hsum]
    · rw [if_neg hcond]
      refine Finset.sum_eq_zero fun s _ => ?_
      by_cases hs_valid :
          (∀ (d : Fin k) (hd : d.1 < k - 2), s d = (idx ⟨d.1, by omega⟩, z0)) ∧
          s u = (h₀, idx ⟨k - 2, by omega⟩) ∧
          ((s v).1 = h₀ ∧ (k - 2) * h₀.1 + (s v).2.1 = ∑ m : Fin (k - 1), (idx m).1)
      · by_cases hsum : ∑ d, w d (s d) = deg
        · exfalso
          have hZ := hw_calc s hs_valid.1 hs_valid.2.1 hs_valid.2.2
          have hsumZ : (∑ d : Fin k, (w d (s d) : ℤ)) = (deg : ℤ) := by exact_mod_cast hsum
          have hsum_nn : 0 ≤ ∑ m : Fin (k - 2), (((idx ⟨m.1, by omega⟩).1 : ℤ) - (h₀.1 : ℤ)) ^ 2 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          rcases lt_or_ge deg K_v with hlt | hge
          · omega
          · have hdeg_eq : deg = K_v := le_antisymm hdeg_le hge
            have h0 : ∑ m : Fin (k - 2), (((idx ⟨m.1, by omega⟩).1 : ℤ) - (h₀.1 : ℤ)) ^ 2 = 0 := by
              omega
            rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at h0
            apply hcond
            refine ⟨hdeg_eq, fun m => ?_⟩
            have hm0 := sq_eq_zero_iff.mp (h0 m (Finset.mem_univ m))
            exact Fin.ext (by omega)
        · rw [if_neg hsum]
      · split_ifs
        · exact hs_zero s (by tauto)
        · rfl
  have hC_t : C.t = ∑ idx : (Fin (k - 1) → Fin M), tprod K (ePoly (K := K) idx) := rfl
  have hcoeff_eq : ∀ deg : ℕ, Φ.coeff deg = ∑ h₀ : Fin M, ∑ idx : (Fin (k - 1) → Fin M),
      (Finset.Nat.antidiagonalTuple k deg).sum (fun j =>
        PiTensorProduct.map (fun d => φ_A d (j d))
          (interchange (PiTensorProduct.map (f h₀) (B h₀).t) (tprod K (ePoly (K := K) idx)))) := by
    intro deg
    dsimp only [PolyFamily.coeff]
    change (Finset.Nat.antidiagonalTuple k deg).sum (fun j =>
      PiTensorProduct.map (fun d => φ_A d (j d)) (interchange A.t C.t)) = _
    rw [hAt, hC_t, map_sum]
    have hsplit_inner : ∀ idx : Fin (k - 1) → Fin M,
        (interchange (∑ h, PiTensorProduct.map (f h) (B h).t)) (tprod K (ePoly (K := K) idx)) =
        ∑ h, interchange (PiTensorProduct.map (f h) (B h).t) (tprod K (ePoly (K := K) idx)) :=
      fun idx => by rw [map_sum, LinearMap.sum_apply]
    simp_rw [hsplit_inner, map_sum]
    rw [Finset.sum_comm]
    calc (∑ idx : Fin (k - 1) → Fin M, ∑ j ∈ Finset.Nat.antidiagonalTuple k deg, ∑ h₀ : Fin M,
            PiTensorProduct.map (fun d => φ_A d (j d))
              (interchange (PiTensorProduct.map (f h₀) (B h₀).t) (tprod K (ePoly (K := K) idx))))
        = ∑ idx : Fin (k - 1) → Fin M, ∑ h₀ : Fin M, ∑ j ∈ Finset.Nat.antidiagonalTuple k deg,
            PiTensorProduct.map (fun d => φ_A d (j d))
              (interchange (PiTensorProduct.map (f h₀) (B h₀).t) (tprod K (ePoly (K := K) idx))) :=
          Finset.sum_congr rfl fun idx _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  let incl_h (h₀ : Fin M) (d : Fin k) :
      ((B h₀).V d ⊗[K] (edgeTensor K u v M).V d) →ₗ[K] Y.V d := bigAddIncl F_Y h₀ d
  have hind_gen : ∀ (deg : ℕ) (hdeg_le : deg ≤ K_v) (h₀ : Fin M) (idx : Fin (k - 1) → Fin M)
      (t : PiTensorProduct K (B h₀).V),
      (Finset.Nat.antidiagonalTuple k deg).sum (fun j =>
        PiTensorProduct.map (fun d => φ_A d (j d))
          (interchange (PiTensorProduct.map (f h₀) t) (tprod K (ePoly (K := K) idx)))) =
      if deg = K_v ∧ (∀ d : Fin (k - 2), idx ⟨d.1, by omega⟩ = h₀) then
        PiTensorProduct.map (incl_h h₀)
          (interchange t (tprod K (eEdge u v (idx ⟨k - 2, by omega⟩))))
      else 0 := fun deg hdeg_le h₀ idx t => by
    induction t using PiTensorProduct.induction_on with
    | smul_tprod α b =>
      have hinc1 : interchange (PiTensorProduct.map (f h₀) (α • tprod K b))
          (tprod K (ePoly (K := K) idx)) =
          α • tprod K (fun d => (f h₀ d (b d)) ⊗ₜ[K] (ePoly (K := K) idx d)) := by
        rw [map_smul, PiTensorProduct.map_tprod, map_smul, LinearMap.smul_apply]
        congr 1; simp [interchange, interchangeOuter, interchangeInner]
      rw [hinc1]
      simp_rw [map_smul]
      rw [← Finset.smul_sum, hterm_calc deg hdeg_le h₀ b idx]
      split_ifs with hcond
      · rw [LinearMap.smul_apply, map_smul]
        congr 1
        have hinc' : interchange (tprod K b) (tprod K (eEdge (K := K) u v (idx ⟨k - 2, by omega⟩))) =
            tprod K (fun d => b d ⊗ₜ[K] eEdge (K := K) u v (idx ⟨k - 2, by omega⟩) d) := by
          simp [interchange, interchangeOuter, interchangeInner]
        rw [hinc', PiTensorProduct.map_tprod]
        rfl
      · exact smul_zero α
    | add x y ihx ihy =>
      have h1 : interchange (PiTensorProduct.map (f h₀) (x + y)) (tprod K (ePoly (K := K) idx)) =
          interchange (PiTensorProduct.map (f h₀) x) (tprod K (ePoly (K := K) idx)) +
          interchange (PiTensorProduct.map (f h₀) y) (tprod K (ePoly (K := K) idx)) := by
        rw [map_add, map_add, LinearMap.add_apply]
      rw [h1, Finset.sum_congr rfl fun j _ =>
        (PiTensorProduct.map (fun d => φ_A d (j d))).map_add _ _,
        Finset.sum_add_distrib, ihx, ihy]
      split_ifs
      · rw [map_add, LinearMap.add_apply, map_add]
      · exact add_zero 0
  refine ⟨K_v, Φ, fun deg hdeg => ?_, ?_⟩
  · rw [hcoeff_eq deg]
    refine Finset.sum_eq_zero fun h₀ _ => Finset.sum_eq_zero fun idx _ => ?_
    rw [hind_gen deg (le_of_lt hdeg) h₀ idx (B h₀).t, if_neg (by omega)]
  · rw [hcoeff_eq K_v]
    change _ = Y.t
    have hYt : Y.t = ∑ h₀ : Fin M,
        PiTensorProduct.map (incl_h h₀) (interchange (B h₀).t (edgeTensor K u v M).t) :=
      bigAdd_t_eq F_Y
    rw [hYt]
    refine Finset.sum_congr rfl fun h₀ _ => ?_
    rw [edgeTensor_t_eq u v huv, map_sum, map_sum]
    let idxOf : Fin M → (Fin (k - 1) → Fin M) := fun c m => if m.1 < k - 2 then h₀ else c
    have hidxOf_inj : Function.Injective idxOf := fun c₁ c₂ h => by
      have := congrFun h ⟨k - 2, by omega⟩
      dsimp [idxOf] at this
      rwa [if_neg (Nat.lt_irrefl _), if_neg (Nat.lt_irrefl _)] at this
    rw [← Finset.sum_subset (s₁ := Finset.univ.image idxOf) (Finset.subset_univ _)]
    · rw [Finset.sum_image (fun c₁ _ c₂ _ h => hidxOf_inj h)]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hind_gen K_v le_rfl h₀ (idxOf c) (B h₀).t]
      have hcond : K_v = K_v ∧ ∀ d : Fin (k - 2), idxOf c ⟨d.1, by omega⟩ = h₀ :=
        ⟨rfl, fun d => dif_pos d.2⟩
      rw [if_pos hcond, show idxOf c ⟨k - 2, by omega⟩ = c from dif_neg (Nat.lt_irrefl _)]
    · intro idx _ hnot
      have hnot_eq : ¬ ∀ d : Fin (k - 2), idx ⟨d.1, by omega⟩ = h₀ := by
        intro hall; apply hnot; rw [Finset.mem_image]
        refine ⟨idx ⟨k - 2, by omega⟩, Finset.mem_univ _, funext fun m => ?_⟩
        dsimp [idxOf]
        split_ifs with hm
        · exact (hall ⟨m.1, hm⟩).symm
        · have hm_eq : m = ⟨k - 2, by omega⟩ := Fin.ext (show m.1 = k - 2 by have := m.2; omega)
          rw [hm_eq]
      rw [hind_gen K_v le_rfl h₀ idx (B h₀).t, if_neg (fun h => hnot_eq h.2)]

theorem theorem_3_4 {K : Type u} [Field K] {k M : ℕ} (hk : 2 ≤ k) (hM : 1 ≤ M)
    (A : TensorObj K k) (B : Fin M → TensorObj K k)
    (hAB : IsAlignedPartialSum A B) :
    Degenerates
      (TensorObj.bigAdd fun h : Fin M =>
        TensorObj.kron (B h)
          (edgeTensor K ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩ M))
      (TensorObj.bigAdd fun _ : Fin (1 + (k - 1) * (M - 1)) => A) := by
  let auxDims : Fin (k - 1) → ℕ := fun _ => M
  have haux_pos : ∀ j : Fin (k - 1), 0 < auxDims j := fun _ => hM
  let D : ℕ := 1 + (k - 1) * (M - 1)
  have hD_eq : 1 + ∑ _ : Fin (k - 1), (M - 1) = D := by simp [D]
  have hC_deg : Degenerates (polyMulTensor K k auxDims) (TensorObj.diagObj K k D) := by
    have hlem := (GTCP34Sol.lemma_3_2 (K := K) (by omega : 1 < k) auxDims haux_pos).2.1
    simpa [auxDims, hD_eq] using hlem
  obtain ⟨hC, hhC⟩ := hC_deg
  have hdeg_AC_AD : Degenerates (TensorObj.kron A (polyMulTensor K k auxDims))
      (TensorObj.kron A (TensorObj.diagObj K k D)) :=
    ⟨0 + hC, GTCP34Sol.degeneratesOfOrder_kron (degeneratesOfOrder_refl A) hhC⟩
  have hdeg_AD_big : Degenerates (TensorObj.kron A (TensorObj.diagObj K k D))
      (TensorObj.bigAdd fun _ : Fin D => A) :=
    ⟨0, GTCP34Sol.degenerates_of_restrict (restrict_kron_diagObj_bigAdd D A)⟩
  exact GTCP34Sol.degenerates_trans (separation_polyMul hk hM A B hAB)
    (GTCP34Sol.degenerates_trans hdeg_AC_AD hdeg_AD_big)



end GTCP34Sol

namespace GTCP35

open MME GraphTensorCP

/-! ### 1. Combinatorial Multinomial Word-Count Bound -/

private theorem inv_add_one_le_choose_mul_pow {N c : ℕ} (hc : c ≤ N) :
    ((N + 1 : ℕ) : ℝ)⁻¹ ≤
      (N.choose c : ℝ) *
        (if N = 0 then 1 else ((c : ℝ) / (N : ℝ)) ^ c * (((N - c : ℕ) : ℝ) / (N : ℝ)) ^ (N -
          c)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · have hc0 : c = 0 := by omega
    subst hc0; simp
  · rw [if_neg hN_pos.ne']
    have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    rcases Nat.eq_zero_or_pos c with rfl | hc_pos
    · simp only [Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, zero_div, pow_zero,
        Nat.sub_zero, div_self hNR_pos.ne', one_pow, mul_one]
      rw [inv_le_one₀ (by positivity)]
      exact_mod_cast Nat.le_add_left 1 N
    · rcases eq_or_lt_of_le hc with rfl | hc_lt
      · simp only [Nat.choose_self, Nat.cast_one, div_self hNR_pos.ne', one_pow, Nat.sub_self,
          pow_zero, mul_one]
        rw [inv_le_one₀ (by positivity)]
        exact_mod_cast Nat.le_add_left 1 c
      · set p : ℝ := (c : ℝ) / (N : ℝ)
        set q : ℝ := ((N - c : ℕ) : ℝ) / (N : ℝ)
        have hp_pos : 0 < p := div_pos (by exact_mod_cast hc_pos) hNR_pos
        have hq_pos : 0 < q := div_pos (by exact_mod_cast (Nat.sub_pos_of_lt hc_lt)) hNR_pos
        let T : ℕ → ℝ := fun k => p ^ k * q ^ (N - k) * (N.choose k : ℝ)
        have hstep : ∀ {k : ℕ}, k < N →
            ((k + 1 : ℕ) : ℝ) * q * T (k + 1) = ((N - k : ℕ) : ℝ) * p * T k := by
          intro k hk
          have hch : (k + 1) * N.choose (k + 1) = (N - k) * N.choose k := by
            rw [mul_comm, Nat.choose_succ_right_eq N k, mul_comm]
          have hchR : ((k + 1 : ℕ) : ℝ) * (N.choose (k + 1) : ℝ) =
              ((N - k : ℕ) : ℝ) * (N.choose k : ℝ) := by exact_mod_cast hch
          have hsub : N - k = (N - (k + 1)) + 1 := by omega
          have hq_pow : q ^ (N - k) = q ^ (N - (k + 1)) * q := by rw [hsub, pow_succ]
          dsimp [T]
          rw [pow_succ p k, hq_pow]
          calc ((k + 1 : ℕ) : ℝ) * q * (p ^ k * p * q ^ (N - (k + 1)) * (N.choose (k + 1) : ℝ))
              = p ^ k * p * q ^ (N - (k + 1)) * q * (((k + 1 : ℕ) : ℝ) * (N.choose (k + 1) : ℝ)) :=
                by ring
            _ = p ^ k * p * q ^ (N - (k + 1)) * q * (((N - k : ℕ) : ℝ) * (N.choose k : ℝ)) :=
                by rw [hchR]
            _ = ((N - k : ℕ) : ℝ) * p * (p ^ k * (q ^ (N - (k + 1)) * q) * (N.choose k : ℝ)) :=
                by ring
        have hinc : ∀ k ≤ c, T k ≤ T c := by
          have hup : ∀ (k m : ℕ), k + m ≤ c → T k ≤ T (k + m) := by
            intro k m
            induction m with
            | zero => intro _; simp
            | succ m ih =>
              intro hkm
              have hlt_N : k + m < N := by omega
              have hrel := hstep hlt_N
              have hineq_nat : (k + m + 1) * (N - c) ≤ c * (N - (k + m)) :=
                Nat.mul_le_mul (by omega) (by omega)
              have hineq_R : ((k + m + 1 : ℕ) : ℝ) * q ≤ ((N - (k + m) : ℕ) : ℝ) * p := by
                dsimp [p, q]
                rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right hNR_pos]
                have : ((k + m + 1) * (N - c) : ℕ) ≤ (N - (k + m)) * c := by
                  rw [mul_comm (N - _)]; exact hineq_nat
                exact_mod_cast this
              have hT_nn : 0 ≤ T (k + m) := by dsimp [T]; positivity
              have hpos_lhs : 0 < ((k + m + 1 : ℕ) : ℝ) * q := mul_pos (by positivity) hq_pos
              have hle_step : T (k + m) ≤ T (k + m + 1) := by
                nlinarith [mul_le_mul_of_nonneg_right hineq_R hT_nn]
              exact (ih (by omega)).trans hle_step
          intro k hkc
          simpa [Nat.add_sub_of_le hkc] using hup k (c - k) (by omega)
        have hdec : ∀ k, c ≤ k → k ≤ N → T k ≤ T c := by
          intro k hck hkN
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hck
          clear hck
          induction m with
          | zero => simp
          | succ m ih =>
            have hcm_lt : c + m < N := by omega
            have hrel := hstep hcm_lt
            have hineq_nat : c * (N - (c + m)) ≤ (c + m + 1) * (N - c) :=
              Nat.mul_le_mul (by omega) (by omega)
            have hineq_R : ((N - (c + m) : ℕ) : ℝ) * p ≤ ((c + m + 1 : ℕ) : ℝ) * q := by
              dsimp [p, q]
              rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right hNR_pos]
              have : ((N - (c + m)) * c : ℕ) ≤ (c + m + 1) * (N - c) := by
                rw [mul_comm]; exact hineq_nat
              exact_mod_cast this
            have hT_nn : 0 ≤ T (c + m) := by dsimp [T]; positivity
            have hpos_lhs : 0 < ((c + m + 1 : ℕ) : ℝ) * q := mul_pos (by positivity) hq_pos
            have hle1 : T (c + m + 1) ≤ T (c + m) := by
              nlinarith [mul_le_mul_of_nonneg_right hineq_R hT_nn]
            exact hle1.trans (ih (by omega))
        have hall : ∀ k ∈ Finset.range (N + 1), T k ≤ T c := by
          intro k hk
          have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rcases le_or_gt k c with hkc | hck
          · exact hinc k hkc
          · exact hdec k (by omega) hkN
        have hpq1 : p + q = 1 := by
          dsimp [p, q]; rw [← add_div, div_eq_one_iff_eq hNR_pos.ne']
          exact_mod_cast Nat.add_sub_of_le hc
        have hsum1 : ∑ k ∈ Finset.range (N + 1), T k = 1 := by
          have := add_pow p q N
          rw [hpq1, one_pow] at this
          simpa [T] using this.symm
        have hsum_le : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * T c := by
          rw [← hsum1]
          simpa using Finset.sum_le_card_nsmul (Finset.range (N + 1)) T (T c) hall
        have hTc_eq : (N.choose c : ℝ) * (p ^ c * q ^ (N - c)) = T c := by dsimp [T]; ring
        rw [hTc_eq, ← one_div, div_le_iff₀ (by positivity)]
        linarith

private theorem sectorWords_card_ge :
    ∀ {s : ℕ} (_hs : 0 < s) (N : ℕ) (c : Fin s → ℕ) (_hsum : ∑ i : Fin s, c i = N),
      let W : Finset (Fin N → Fin s) :=
        Finset.univ.filter fun w => ∀ i : Fin s, (Finset.univ.filter fun r => w r = i).card = c i
      1 ≤ W.card ∧
      (((N + 1 : ℕ) : ℝ) ^ s)⁻¹ *
          (∏ i : Fin s, if c i = 0 then (1 : ℝ) else ((N : ℝ) / (c i : ℝ)) ^ (c i)) ≤
        (W.card : ℝ)
  | 0, _hs, _, _, _ => by omega
  | 1, _, N, c, hsum => by
    have hc0 : c 0 = N := by simpa [Fin.sum_univ_one] using hsum
    intro W
    have hW_eq : W = {fun _ => 0} := by
      ext w
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _
        funext r; exact Subsingleton.elim (w r) 0
      · rintro rfl i
        rw [Subsingleton.elim i 0, hc0]
        simp
    rw [hW_eq, Finset.card_singleton, Nat.cast_one, pow_one, Fin.prod_univ_one, hc0]
    refine ⟨le_rfl, ?_⟩
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      rw [if_neg hN.ne', div_self hNR, one_pow, mul_one, inv_le_one₀ (by positivity)]
      exact_mod_cast Nat.le_add_left 1 N
  | s + 2, _, N, c, hsum => by
    intro W
    have hc0_le : c 0 ≤ N := by
      rw [← hsum, Fin.sum_univ_succ]; omega
    set N' : ℕ := N - c 0
    let c' : Fin (s + 1) → ℕ := fun j => c j.succ
    have hsum' : ∑ j : Fin (s + 1), c' j = N' := by
      have := Fin.sum_univ_succ c
      rw [hsum] at this
      dsimp [c', N']; omega
    obtain ⟨hcard_pos', hbound'⟩ := sectorWords_card_ge (Nat.succ_pos s) N' c' hsum'
    set W' : Finset (Fin N' → Fin (s + 1)) :=
      Finset.univ.filter fun w' =>
        ∀ j : Fin (s + 1), (Finset.univ.filter fun r => w' r = j).card = c' j
    have hcompl_card : ∀ S ∈ Finset.powersetCard (c 0) (Finset.univ : Finset (Fin N)),
        Sᶜ.card = N' := by
      intro S hS
      have hSc := (Finset.mem_powersetCard.mp hS).2
      rw [Finset.card_compl, Fintype.card_fin, hSc]
    let buildWord : ∀ (S : Finset (Fin N)),
        S ∈ Finset.powersetCard (c 0) Finset.univ → (Fin N' → Fin (s + 1)) → (Fin N →
          Fin (s + 2)) :=
      fun S hS w' r =>
        if hr : r ∈ S then 0
        else (w' ((Sᶜ.orderIsoOfFin (hcompl_card S hS)).symm ⟨r, Finset.mem_compl.mpr hr⟩)).succ
    have hcard_mul : (Finset.powersetCard (c 0) (Finset.univ : Finset (Fin N))).card * W'.card ≤
        W.card := by
      rw [← Finset.card_product]
      refine Finset.card_le_card_of_injOn
        (fun p => if hp : p.1 ∈ Finset.powersetCard (c 0) Finset.univ then buildWord p.1 hp p.2
          else fun _ => 0)
        (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_)
      · obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
        dsimp only
        rw [dif_pos hp1]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
        refine Fin.cases ?_ (fun j => ?_) i
        · have hfilt0 : (Finset.univ.filter fun r => buildWord p.1 hp1 p.2 r = 0) = p.1 := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, buildWord]
            by_cases hr : r ∈ p.1
            · simp [hr]
            · simp [hr, Fin.succ_ne_zero]
          rw [hfilt0]
          exact (Finset.mem_powersetCard.mp hp1).2
        · set e := p.1ᶜ.orderIsoOfFin (hcompl_card p.1 hp1)
          have hfiltj : (Finset.univ.filter fun r => buildWord p.1 hp1 p.2 r = j.succ) =
              (Finset.univ.filter fun u : Fin N' => p.2 u = j).map
                ⟨fun u => (e u).1, fun u₁ u₂ h' => e.injective (Subtype.ext h')⟩ := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, buildWord]
            by_cases hr : r ∈ p.1
            · simp only [dif_pos hr, (Fin.succ_ne_zero j).symm, false_iff]
              rintro ⟨u, _, rfl⟩
              exact Finset.mem_compl.mp (e u).2 hr
            · simp only [dif_neg hr, Fin.succ_inj]
              constructor
              · intro hw
                exact ⟨e.symm ⟨r, Finset.mem_compl.mpr hr⟩, hw,
                  congrArg Subtype.val (e.apply_symm_apply ⟨r, Finset.mem_compl.mpr hr⟩)⟩
              · rintro ⟨u, hu, hr_eq⟩
                have heq_sub : (⟨r, Finset.mem_compl.mpr hr⟩ : {x // x ∈ p.1ᶜ}) = e u :=
                  Subtype.ext hr_eq.symm
                have hsymm : (p.1ᶜ.orderIsoOfFin (hcompl_card p.1 hp1)).symm (e u) = u :=
                  e.symm_apply_apply u
                rw [heq_sub, hsymm, hu]
          rw [hfiltj, Finset.card_map]
          exact (Finset.mem_filter.mp hp2).2 j
      · obtain ⟨hp1₁, _⟩ := Finset.mem_product.mp hp₁
        obtain ⟨hp1₂, _⟩ := Finset.mem_product.mp hp₂
        dsimp only at heq
        rw [dif_pos hp1₁, dif_pos hp1₂] at heq
        have hS_eq : p₁.1 = p₂.1 := by
          ext r
          have hr := congrFun heq r
          dsimp [buildWord] at hr
          by_cases h1 : r ∈ p₁.1 <;> by_cases h2 : r ∈ p₂.1
          · simp [h1, h2]
          · simp [h1, h2, (Fin.succ_ne_zero _).symm] at hr
          · simp [h1, h2, Fin.succ_ne_zero] at hr
          · simp [h1, h2]
        cases p₁ with | mk S₁ w₁ =>
        cases p₂ with | mk S₂ w₂ =>
        dsimp at hS_eq hp1₁ hp1₂ heq
        subst hS_eq
        refine Prod.ext rfl (funext fun u => ?_)
        set e := S₁ᶜ.orderIsoOfFin (hcompl_card S₁ hp1₁)
        have hr := congrFun heq (e u).1
        have hnot : (e u).1 ∉ S₁ := Finset.mem_compl.mp (e u).2
        dsimp [buildWord] at hr
        rw [if_neg hnot, if_neg hnot] at hr
        have h1 := Fin.succ_injective _ hr
        have hsymm : (S₁ᶜ.orderIsoOfFin (hcompl_card S₁ hp1₁)).symm (e u) = u :=
          e.symm_apply_apply u
        simpa [hsymm] using h1
    have hpow_card : (Finset.powersetCard (c 0) (Finset.univ : Finset (Fin N))).card =
        N.choose (c 0) := by simp
    rw [hpow_card] at hcard_mul
    have h1_le : 1 ≤ W.card :=
      (Nat.mul_pos (Nat.choose_pos hc0_le) hcard_pos').trans_le hcard_mul
    refine ⟨h1_le, ?_⟩
    have hbin := inv_add_one_le_choose_mul_pow hc0_le
    have hN'_le_N : (((N + 1 : ℕ) : ℝ) ^ (s + 1))⁻¹ ≤ (((N' + 1 : ℕ) : ℝ) ^ (s + 1))⁻¹ :=
      inv_anti₀ (by positivity)
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : N' + 1 ≤ N + 1)) _)
    rw [pow_succ', mul_inv, Fin.prod_univ_succ]
    refine le_trans ?_ (by exact_mod_cast hcard_mul : (N.choose (c 0) : ℝ) * (W'.card : ℝ) ≤
      (W.card : ℝ))
    rcases Nat.eq_zero_or_pos N with rfl | hN_pos
    · have hc0_0 : c 0 = 0 := by omega
      have hN'0 : N' = 0 := by dsimp [N']; omega
      have hc'0 : ∀ j, c' j = 0 := fun j => by
        have := Finset.sum_eq_zero_iff.mp (hsum'.trans hN'0) j (Finset.mem_univ j)
        exact this
      have hcs0 : ∀ j : Fin (s + 1), c j.succ = 0 := hc'0
      simp only [hc0_0, hcs0, ↓reduceIte, Finset.prod_const_one, zero_add, Nat.cast_one,
        one_pow, inv_one, mul_one, Nat.choose_self, one_mul]
      exact_mod_cast hcard_pos'
    · rw [if_neg hN_pos.ne'] at hbin
      have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
      rcases Nat.eq_zero_or_pos N' with hN'0 | hN'_pos
      · have hc0_N : c 0 = N := by dsimp [N'] at hN'0; omega
        have hc'0 : ∀ j : Fin (s + 1), c j.succ = 0 := fun j =>
          Finset.sum_eq_zero_iff.mp (hsum'.trans hN'0) j (Finset.mem_univ j)
        simp only [hc0_N, if_neg hN_pos.ne', div_self hNR_pos.ne', one_pow, hc'0, ↓reduceIte,
          Finset.prod_const_one, mul_one, Nat.choose_self, Nat.cast_one, one_mul]
        calc (((N + 1 : ℕ) : ℝ))⁻¹ * (((N + 1 : ℕ) : ℝ) ^ (s + 1))⁻¹
            ≤ 1 * 1 := mul_le_mul
              ((inv_le_one₀ (by positivity)).mpr (by exact_mod_cast Nat.le_add_left 1 N))
              ((inv_le_one₀ (by positivity)).mpr
                (one_le_pow₀ (by exact_mod_cast Nat.le_add_left 1 N)))
              (by positivity) zero_le_one
          _ ≤ (W'.card : ℝ) := by simpa using (by exact_mod_cast hcard_pos' : (1 : ℝ) ≤ W'.card)
      · have hN'R_pos : (0 : ℝ) < (N' : ℝ) := by exact_mod_cast hN'_pos
        have hprod_scale :
            (∏ j : Fin (s + 1),
              if c j.succ = 0 then (1 : ℝ) else ((N : ℝ) / (c j.succ : ℝ)) ^ (c j.succ)) =
            ((N : ℝ) / (N' : ℝ)) ^ N' *
              ∏ j : Fin (s + 1),
                if c' j = 0 then (1 : ℝ) else ((N' : ℝ) / (c' j : ℝ)) ^ (c' j) := by
          have h1 : ((N : ℝ) / (N' : ℝ)) ^ N' =
              ∏ j : Fin (s + 1), ((N : ℝ) / (N' : ℝ)) ^ (c' j) := by
            rw [← hsum', ← Finset.prod_pow_eq_pow_sum]
          rw [h1, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          dsimp [c']
          by_cases hcj : c j.succ = 0
          · simp [hcj]
          · rw [if_neg hcj, if_neg hcj, ← mul_pow, div_mul_div_cancel₀ hN'R_pos.ne']
        rw [hprod_scale]
        rcases Nat.eq_zero_or_pos (c 0) with hc0_0 | hc0_pos
        · have hN'_eq : N' = N := by dsimp [N']; omega
          simp only [hc0_0, ↓reduceIte, hN'_eq, div_self hNR_pos.ne', one_pow, one_mul,
            Nat.choose_zero_right, Nat.cast_one]
          have h1 : (((N + 1 : ℕ) : ℝ))⁻¹ ≤ 1 :=
            (inv_le_one₀ (by positivity)).mpr (by exact_mod_cast Nat.le_add_left 1 N)
          calc (((N + 1 : ℕ) : ℝ))⁻¹ * (((N + 1 : ℕ) : ℝ) ^ (s + 1))⁻¹ *
                (∏ j : Fin (s + 1),
                  if c' j = 0 then (1 : ℝ) else ((N : ℝ) / (c' j : ℝ)) ^ c' j)
              ≤ 1 * (((N + 1 : ℕ) : ℝ) ^ (s + 1))⁻¹ *
                  (∏ j : Fin (s + 1),
                    if c' j = 0 then (1 : ℝ) else ((N : ℝ) / (c' j : ℝ)) ^ c' j) := by gcongr
            _ = (((N' + 1 : ℕ) : ℝ) ^ (s + 1))⁻¹ *
                  (∏ j : Fin (s + 1),
                    if c' j = 0 then (1 : ℝ) else ((N' : ℝ) / (c' j : ℝ)) ^ c' j) := by
                rw [one_mul, hN'_eq]
            _ ≤ (W'.card : ℝ) := hbound'
        · rw [if_neg hc0_pos.ne']
          have hbin_mul : (((N + 1 : ℕ) : ℝ))⁻¹ *
              (((N : ℝ) / (c 0 : ℝ)) ^ (c 0) * ((N : ℝ) / (N' : ℝ)) ^ N') ≤
              (N.choose (c 0) : ℝ) := by
            have hc0R_ne : (c 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc0_pos.ne'
            have hcancel : (((c 0 : ℝ) / (N : ℝ)) ^ (c 0) * ((N' : ℝ) / (N : ℝ)) ^ N') *
                (((N : ℝ) / (c 0 : ℝ)) ^ (c 0) * ((N : ℝ) / (N' : ℝ)) ^ N') = 1 := by
              calc (((c 0 : ℝ) / (N : ℝ)) ^ (c 0) * ((N' : ℝ) / (N : ℝ)) ^ N') *
                    (((N : ℝ) / (c 0 : ℝ)) ^ (c 0) * ((N : ℝ) / (N' : ℝ)) ^ N')
                  = (((c 0 : ℝ) / (N : ℝ)) * ((N : ℝ) / (c 0 : ℝ))) ^ (c 0) *
                      (((N' : ℝ) / (N : ℝ)) * ((N : ℝ) / (N' : ℝ))) ^ N' := by
                      rw [mul_pow, mul_pow]; ring
                _ = 1 := by
                    rw [div_mul_div_cancel₀ hNR_pos.ne', div_self hc0R_ne, one_pow,
                      div_mul_div_cancel₀ hNR_pos.ne', div_self hN'R_pos.ne', one_pow, mul_one]
            have hm := mul_le_mul_of_nonneg_right hbin
              (by positivity : 0 ≤ ((N : ℝ) / (c 0 : ℝ)) ^ (c 0) * ((N : ℝ) / (N' : ℝ)) ^ N')
            rwa [mul_assoc (N.choose (c 0) : ℝ), hcancel, mul_one] at hm
          set P' : ℝ := ∏ j : Fin (s + 1),
            if c' j = 0 then (1 : ℝ) else ((N' : ℝ) / (c' j : ℝ)) ^ c' j
          have hP'_nn : 0 ≤ P' :=
            Finset.prod_nonneg fun j _ => by dsimp [c']; split_ifs <;> positivity
          have h2 : (((N + 1 : ℕ) : ℝ) ^ (s + 1))⁻¹ * P' ≤ (W'.card : ℝ) :=
            (mul_le_mul_of_nonneg_right hN'_le_N hP'_nn).trans hbound'
          calc (((N + 1 : ℕ) : ℝ))⁻¹ * (((N + 1 : ℕ) : ℝ) ^ (s + 1))⁻¹ *
                (((N : ℝ) / (c 0 : ℝ)) ^ (c 0) * (((N : ℝ) / (N' : ℝ)) ^ N' * P'))
              = ((((N + 1 : ℕ) : ℝ))⁻¹ *
                  (((N : ℝ) / (c 0 : ℝ)) ^ (c 0) * ((N : ℝ) / (N' : ℝ)) ^ N')) *
                ((((N + 1 : ℕ) : ℝ) ^ (s + 1))⁻¹ * P') := by ring
            _ ≤ (N.choose (c 0) : ℝ) * (W'.card : ℝ) :=
                mul_le_mul hbin_mul h2 (by positivity) (Nat.cast_nonneg _)

/-! ### 2. Spectral Properties of `edgeTensor` and `TensorObj` -/

private lemma spec_apply_ge_one_of_t_ne_zero {K : Type u} [Field K] {k : ℕ} (hk : 1 < k)
    (φ : Spec K k hk) (X : TensorObj K k) (hX : X.t ≠ 0) :
    1 ≤ φ (TensorQ.toQ X) := by
  have hne : TensorQ.toQ X ≠ (0 : TensorQ K k) := by
    intro h0
    have hle : TensorQ.le (TensorQ.toQ X) (TensorQ.toQ (TensorObj.zeroObj : TensorObj K k)) := by
      change TensorQ.le (TensorQ.toQ X) 0
      rw [h0]
      exact (TensorQ.tensorStrassen K k hk).le_refl 0
    have hrest : TensorObj.Restrict X TensorObj.zeroObj :=
      (TensorQ.le_toQ X TensorObj.zeroObj).mp hle
    obtain ⟨f, hf⟩ := hrest
    apply hX
    rw [← hf]
    have hzt : (TensorObj.zeroObj : TensorObj K k).t = 0 := rfl
    rw [hzt, map_zero]
  have harch := (TensorQ.tensorStrassen K k hk).lower_archimedean (TensorQ.toQ X)
  have h1 : TensorQ.le (1 : TensorQ K k) (TensorQ.toQ X) := by
    rcases harch with h0 | h1
    · exact absurd h0 hne
    · exact h1
  have hm := φ.monotone' h1
  change φ (1 : TensorQ K k) ≤ φ (TensorQ.toQ X) at hm
  rwa [map_one] at hm

private def edgeLab' {k M : ℕ} (u v : Fin k) (c : Fin M)
    (i j : Fin k) : Fin (edgeDim u v M i j) :=
  if h1 : i = u ∧ j = v then Fin.cast (by simp [edgeDim, h1]) c
  else if h2 : i = v ∧ j = u then Fin.cast (by simp [edgeDim, h2]) c
  else ⟨0, by simp [edgeDim, h1, h2]⟩

private lemma edgeLab'_isSymm {k M : ℕ} (u v : Fin k) (c : Fin M) :
    IsSymmLabel (edgeLab' u v c) := by
  intro i j
  dsimp [edgeLab']
  by_cases h1 : i = u ∧ j = v
  · rcases h1 with ⟨rfl, rfl⟩
    by_cases huv : i = j <;> simp [huv]
  · by_cases h2 : i = v ∧ j = u
    · rcases h2 with ⟨rfl, rfl⟩
      by_cases huv : j = i <;> simp [huv]
    · have h1' : ¬ (j = u ∧ i = v) := fun h => h2 ⟨h.2, h.1⟩
      have h2' : ¬ (j = v ∧ i = u) := fun h => h1 ⟨h.2, h.1⟩
      simp [h1, h2, h1', h2']

private noncomputable def eEdge' {K : Type u} [Field K] {k M : ℕ} (u v : Fin k) (c : Fin M)
    (d : Fin k) : (edgeTensor K u v M).V d :=
  Pi.single (edgeLab' u v c d) (1 : K)

private lemma edgeTensor_t_eq' {K : Type u} [Field K] {k M : ℕ} (u v : Fin k) (huv : u ≠ v) :
    (edgeTensor K u v M).t = ∑ c : Fin M, tprod K (eEdge' (K := K) u v c) := by
  classical
  dsimp only [edgeTensor, wt]
  let emb : Fin M ↪ ((i : Fin k) → (j : Fin k) → Fin (edgeDim u v M i j)) :=
    ⟨edgeLab' u v, fun c₁ c₂ h => by
      have hval := congrArg Fin.val (congrFun (congrFun h u) v)
      dsimp [edgeLab'] at hval
      rw [dif_pos ⟨rfl, rfl⟩, dif_pos ⟨rfl, rfl⟩] at hval
      exact Fin.ext hval⟩
  have hfilt : Finset.univ.filter
      (fun lab : (i : Fin k) → (j : Fin k) → Fin (edgeDim u v M i j) => IsSymmLabel lab) =
      Finset.univ.map emb := by
    ext lab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hsymm
      let c : Fin M := Fin.cast (by simp [edgeDim, huv]) (lab u v)
      refine ⟨c, ?_⟩
      funext i j
      ext
      by_cases h1 : i = u ∧ j = v
      · have hlhs : (emb c i j).1 = c.1 := by
          change (edgeLab' u v c i j).1 = c.1; dsimp only [edgeLab']; rw [dif_pos h1]; rfl
        have hrhs : (lab i j).1 = (lab u v).1 := by cases h1.1; cases h1.2; rfl
        rw [hlhs, hrhs]; rfl
      · by_cases h2 : i = v ∧ j = u
        · have hlhs : (emb c i j).1 = c.1 := by
            change (edgeLab' u v c i j).1 = c.1; dsimp only [edgeLab']; rw [dif_neg h1, dif_pos h2]; rfl
          have hrhs : (lab i j).1 = (lab v u).1 := by cases h2.1; cases h2.2; rfl
          rw [hlhs, hrhs, ← hsymm u v]; rfl
        · have hdim : edgeDim u v M i j = 1 := by simp [edgeDim, h1, h2]
          have hA := (emb c i j).2
          have hB := (lab i j).2
          omega
    · rintro ⟨c, rfl⟩
      exact edgeLab'_isSymm u v c
  rw [hfilt, Finset.sum_map]
  rfl

private lemma edgeTensor_le_diagObj {K : Type u} [Field K] {k M : ℕ}
    (u v : Fin k) (huv : u ≠ v) :
    TensorObj.Restrict (edgeTensor K u v M) (TensorObj.diagObj K k M) := by
  let f : ∀ d : Fin k, (TensorObj.diagObj K k M).V d →ₗ[K] (edgeTensor K u v M).V d := fun d =>
    { toFun := fun vD => ∑ c : Fin M, vD c • eEdge' u v c d
      map_add' := fun x y => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        change (x c + y c) • eEdge' u v c d = _
        rw [add_smul]
      map_smul' := fun α x => by
        change (∑ c : Fin M, (α * x c) • eEdge' u v c d) = α • ∑ c : Fin M, x c • eEdge' u v c d
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [smul_smul] }
  refine ⟨f, ?_⟩
  have htDiag : (TensorObj.diagObj K k M).t =
      ∑ c : Fin M, tprod K (s := (TensorObj.diagObj K k M).V) (fun _ => Pi.single c (1 : K)) := rfl
  change PiTensorProduct.map f (TensorObj.diagObj K k M).t = (edgeTensor K u v M).t
  rw [htDiag, edgeTensor_t_eq' u v huv, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  erw [PiTensorProduct.map_tprod]
  congr 1; funext d
  dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single c]
  · rw [Pi.single_eq_same, one_smul]
  · intro c' _ hc'; rw [Pi.single_eq_of_ne hc', zero_smul]
  · intro hc; exact absurd (Finset.mem_univ c) hc

private lemma edgeTensor_one_equiv {K : Type u} [Field K] {k : ℕ}
    (u v : Fin k) (huv : u ≠ v) :
    TensorQ.toQ (edgeTensor K u v 1) = (1 : TensorQ K k) := by
  apply Quotient.sound
  constructor
  · let f₁ : ∀ d : Fin k, TensorObj.oneObj.V d →ₗ[K] (edgeTensor K u v 1).V d := fun d =>
      { toFun := fun (α : K) => α • eEdge' u v 0 d
        map_add' := fun (x y : K) => add_smul x y _
        map_smul' := fun (c x : K) => by
          change (c * x) • eEdge' u v 0 d = c • (x • eEdge' u v 0 d)
          rw [smul_smul] }
    refine ⟨f₁, ?_⟩
    have htOne : (TensorObj.oneObj : TensorObj K k).t =
        tprod K (s := TensorObj.oneObj.V) (fun _ => (1 : K)) := rfl
    change PiTensorProduct.map f₁ (TensorObj.oneObj : TensorObj K k).t = (edgeTensor K u v 1).t
    rw [htOne, edgeTensor_t_eq' u v huv, Fin.sum_univ_one]
    erw [PiTensorProduct.map_tprod]
    congr 1; funext d
    change (1 : K) • eEdge' (K := K) (M := 1) u v (0 : Fin 1) d =
      eEdge' (K := K) (M := 1) u v (0 : Fin 1) d
    rw [one_smul]
  · let f₂ : ∀ d : Fin k, (edgeTensor K u v 1).V d →ₗ[K] TensorObj.oneObj.V d := fun d =>
      { toFun := fun x => (x (edgeLab' u v 0 d) : K)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine ⟨f₂, ?_⟩
    change PiTensorProduct.map f₂ (edgeTensor K u v 1).t = tprod K (fun _ => (1 : K))
    rw [edgeTensor_t_eq' u v huv, Fin.sum_univ_one, PiTensorProduct.map_tprod]
    congr 1; funext d
    change (Pi.single (edgeLab' u v 0 d) (1 : K) :
        ((j : Fin k) → Fin (edgeDim u v 1 d j)) → K) (edgeLab' u v 0 d) = 1
    rw [Pi.single_eq_same]

private def edgeCoordEquivJ {k a b : ℕ} (u v d j : Fin k) :
    (Fin (edgeDim u v a d j) × Fin (edgeDim u v b d j)) ≃ Fin (edgeDim u v (a * b) d j) :=
  if h : (d = u ∧ j = v) ∨ (d = v ∧ j = u) then
    have ha : edgeDim u v a d j = a := by dsimp [edgeDim]; rw [if_pos h]
    have hb : edgeDim u v b d j = b := by dsimp [edgeDim]; rw [if_pos h]
    have hab : edgeDim u v (a * b) d j = a * b := by dsimp [edgeDim]; rw [if_pos h]
    (Equiv.prodCongr (finCongr ha) (finCongr hb)).trans
      ((finProdFinEquiv (m := a) (n := b)).trans (finCongr hab).symm)
  else
    have ha : edgeDim u v a d j = 1 := by dsimp [edgeDim]; rw [if_neg h]
    have hb : edgeDim u v b d j = 1 := by dsimp [edgeDim]; rw [if_neg h]
    have hab : edgeDim u v (a * b) d j = 1 := by dsimp [edgeDim]; rw [if_neg h]
    { toFun := fun _ => Fin.cast hab.symm 0
      invFun := fun _ => (Fin.cast ha.symm 0, Fin.cast hb.symm 0)
      left_inv := fun ⟨x, y⟩ => by
        have hx := x.2; have hy := y.2
        ext <;> simp <;> omega
      right_inv := fun z => by
        have hz := z.2
        ext; simp; omega }

private def edgeCoordEquiv {k a b : ℕ} (u v d : Fin k) :
    (((j : Fin k) → Fin (edgeDim u v a d j)) × ((j : Fin k) → Fin (edgeDim u v b d j))) ≃
      ((j : Fin k) → Fin (edgeDim u v (a * b) d j)) where
  toFun p j := edgeCoordEquivJ u v d j (p.1 j, p.2 j)
  invFun q :=
    (fun j => ((edgeCoordEquivJ u v d j).symm (q j)).1,
     fun j => ((edgeCoordEquivJ u v d j).symm (q j)).2)
  left_inv p := by ext j <;> simp
  right_inv q := by funext j; simp

private lemma edgeCoordEquiv_edgeLab {k a b : ℕ} (u v d : Fin k)
    (c₁ : Fin a) (c₂ : Fin b) :
    edgeCoordEquiv u v d (edgeLab' u v c₁ d, edgeLab' u v c₂ d) =
      edgeLab' u v (finProdFinEquiv (c₁, c₂)) d := by
  funext j; ext
  change (edgeCoordEquivJ u v d j (edgeLab' u v c₁ d j, edgeLab' u v c₂ d j)).1 =
    (edgeLab' u v (finProdFinEquiv (c₁, c₂)) d j).1
  dsimp only [edgeCoordEquivJ]
  split_ifs with h
  · have hval : ∀ {m : ℕ} (c : Fin m), (edgeLab' u v c d j).1 = c.1 := fun {m} c => by
      dsimp only [edgeLab']
      rcases h with h1 | h2
      · rw [dif_pos h1]; rfl
      · by_cases h1 : d = u ∧ j = v
        · rw [dif_pos h1]; rfl
        · rw [dif_neg h1, dif_pos h2]; rfl
    have hlhs :
        (((Equiv.prodCongr (finCongr (by dsimp [edgeDim]; rw [if_pos h] : edgeDim u v a d j = a))
            (finCongr (by dsimp [edgeDim]; rw [if_pos h] : edgeDim u v b d j = b))).trans
          ((finProdFinEquiv (m := a) (n := b)).trans
            (finCongr (by dsimp [edgeDim]; rw [if_pos h] : edgeDim u v (a * b) d j = a * b)).symm))
          (edgeLab' u v c₁ d j, edgeLab' u v c₂ d j)).1 =
        (finProdFinEquiv (c₁, c₂)).1 := by
      simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, finCongr_symm,
        finCongr_apply, Fin.val_cast]
      refine congrArg (fun p => (finProdFinEquiv (m := a) (n := b) p).1) ?_
      ext <;> simp [hval]
    rw [hlhs, hval]
  · have hdim : edgeDim u v (a * b) d j = 1 := by dsimp [edgeDim]; rw [if_neg h]
    have hR := (edgeLab' u v (finProdFinEquiv (c₁, c₂)) d j).2
    simp only [Equiv.coe_fn_mk, Fin.val_cast, Fin.val_zero]
    omega

private lemma interchange_tprod' {K : Type u} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V W : ι → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (v : ∀ i, V i) (w : ∀ i, W i) :
    interchange (tprod K v) (tprod K w) = tprod K (fun i => v i ⊗ₜ[K] w i) := by
  show (interchange (tprod K v)) (tprod K w) = _
  unfold interchange
  rw [PiTensorProduct.lift.tprod]
  show (PiTensorProduct.lift (interchangeInner v)) (tprod K w) = _
  rw [PiTensorProduct.lift.tprod]
  rfl

private noncomputable def edgeBasisVec {K : Type u} [Field K] {k M : ℕ}
    (u v d : Fin k) (x : (j : Fin k) → Fin (edgeDim u v M d j)) :
    (edgeTensor K u v M).V d :=
  Pi.single x (1 : K)

private lemma edgeTensor_mul_equiv {K : Type u} [Field K] {k a b : ℕ}
    (u v : Fin k) (huv : u ≠ v) :
    TensorQ.toQ (edgeTensor K u v (a * b)) =
      TensorQ.toQ (edgeTensor K u v a) * TensorQ.toQ (edgeTensor K u v b) := by
  rw [← TensorQ.toQ_kron]
  apply Quotient.sound
  have heEdge_apply : ∀ {M : ℕ} (c : Fin M) (d : Fin k)
      (x : (j : Fin k) → Fin (edgeDim u v M d j)),
      eEdge' (K := K) u v c d x = if x = edgeLab' u v c d then 1 else 0 := fun {M} c d x => by
    change (Pi.single (edgeLab' u v c d) (1 : K) :
        ((j : Fin k) → Fin (edgeDim u v M d j)) → K) x = _
    rw [Pi.single_apply]
  have hsum_inter :
      interchange (∑ c₁ : Fin a, tprod K (eEdge' (K := K) u v c₁))
          (∑ c₂ : Fin b, tprod K (eEdge' (K := K) u v c₂)) =
        ∑ p : Fin a × Fin b,
          interchange (tprod K (eEdge' (K := K) u v p.1)) (tprod K (eEdge' (K := K) u v p.2)) := by
    conv_lhs => arg 1; rw [map_sum]
    rw [LinearMap.sum_apply]
    simp_rw [map_sum]
    exact (Fintype.sum_prod_type' _).symm
  constructor
  · let f : ∀ d : Fin k,
        ((edgeTensor K u v a).V d ⊗[K] (edgeTensor K u v b).V d) →ₗ[K]
          (edgeTensor K u v (a * b)).V d := fun d =>
      TensorProduct.lift
        { toFun := fun (g₁ : ((j : Fin k) → Fin (edgeDim u v a d j)) → K) =>
            { toFun := fun (g₂ : ((j : Fin k) → Fin (edgeDim u v b d j)) → K) y =>
                let p := (edgeCoordEquiv u v d).symm y
                g₁ p.1 * g₂ p.2
              map_add' := fun x y => by
                funext z; dsimp only; exact mul_add _ _ _
              map_smul' := fun c x => by
                funext z; dsimp only; exact (mul_left_comm c _ _).symm }
          map_add' := fun x y => by
            apply LinearMap.ext; intro g₂; funext z; dsimp only; exact add_mul _ _ _
          map_smul' := fun c x => by
            apply LinearMap.ext; intro g₂; funext z; dsimp only; exact mul_assoc _ _ _ }
    refine ⟨f, ?_⟩
    have hf_tmul : ∀ (d : Fin k) (c₁ : Fin a) (c₂ : Fin b),
        f d (eEdge' u v c₁ d ⊗ₜ[K] eEdge' u v c₂ d) =
          eEdge' u v (finProdFinEquiv (c₁, c₂)) d := fun d c₁ c₂ => by
      funext y
      change (eEdge' (K := K) u v c₁ d ((edgeCoordEquiv u v d).symm y).1) *
          (eEdge' (K := K) u v c₂ d ((edgeCoordEquiv u v d).symm y).2) =
        eEdge' (K := K) u v (finProdFinEquiv (c₁, c₂)) d y
      rw [heEdge_apply, heEdge_apply, heEdge_apply, ← edgeCoordEquiv_edgeLab u v d c₁ c₂]
      by_cases hy : y = edgeCoordEquiv u v d (edgeLab' u v c₁ d, edgeLab' u v c₂ d)
      · subst hy; rw [Equiv.symm_apply_apply]; simp
      · have hne : (edgeCoordEquiv u v d).symm y ≠ (edgeLab' u v c₁ d, edgeLab' u v c₂ d) :=
          fun h => hy ((Equiv.symm_apply_eq _).mp h)
        rw [if_neg hy]
        by_cases h1 : ((edgeCoordEquiv u v d).symm y).1 = edgeLab' u v c₁ d
        · have h2 : ((edgeCoordEquiv u v d).symm y).2 ≠ edgeLab' u v c₂ d :=
            fun h => hne (Prod.ext h1 h)
          simp [h2]
        · simp [h1]
    change PiTensorProduct.map f (interchange (edgeTensor K u v a).t (edgeTensor K u v b).t) =
      (edgeTensor K u v (a * b)).t
    rw [edgeTensor_t_eq' u v huv, edgeTensor_t_eq' u v huv, edgeTensor_t_eq' u v huv]
    rw [hsum_inter, map_sum]
    refine Fintype.sum_equiv finProdFinEquiv _ _ fun p => ?_
    rw [interchange_tprod', PiTensorProduct.map_tprod]
    congr 1; funext d; exact hf_tmul d p.1 p.2
  · let g : ∀ d : Fin k,
        (edgeTensor K u v (a * b)).V d →ₗ[K]
          ((edgeTensor K u v a).V d ⊗[K] (edgeTensor K u v b).V d) := fun d =>
      { toFun := fun (h : ((j : Fin k) → Fin (edgeDim u v (a * b) d j)) → K) =>
          ∑ y : ((j : Fin k) → Fin (edgeDim u v (a * b) d j)),
            h y • (edgeBasisVec (K := K) u v d ((edgeCoordEquiv u v d).symm y).1 ⊗ₜ[K]
                   edgeBasisVec (K := K) u v d ((edgeCoordEquiv u v d).symm y).2)
        map_add' := fun (x₁ x₂ : ((j : Fin k) → Fin (edgeDim u v (a * b) d j)) → K) => by
          change (∑ y, (x₁ y + x₂ y) • _) = (∑ y, x₁ y • _) + ∑ y, x₂ y • _
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          erw [add_smul]
        map_smul' := fun c (h : ((j : Fin k) → Fin (edgeDim u v (a * b) d j)) → K) => by
          change (∑ y, (c * h y) • _) = c • ∑ y, h y • _
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          erw [smul_smul] }
    refine ⟨g, ?_⟩
    have hg_single : ∀ (d : Fin k) (c₁ : Fin a) (c₂ : Fin b),
        g d (eEdge' u v (finProdFinEquiv (c₁, c₂)) d) =
          eEdge' u v c₁ d ⊗ₜ[K] eEdge' u v c₂ d := fun d c₁ c₂ => by
      change ∑ y : ((j : Fin k) → Fin (edgeDim u v (a * b) d j)),
        eEdge' (K := K) u v (finProdFinEquiv (c₁, c₂)) d y •
          (edgeBasisVec (K := K) u v d ((edgeCoordEquiv u v d).symm y).1 ⊗ₜ[K]
           edgeBasisVec (K := K) u v d ((edgeCoordEquiv u v d).symm y).2) =
        eEdge' u v c₁ d ⊗ₜ[K] eEdge' u v c₂ d
      have hlab := edgeCoordEquiv_edgeLab u v d c₁ c₂
      rw [Finset.sum_eq_single (edgeCoordEquiv u v d (edgeLab' u v c₁ d, edgeLab' u v c₂ d))]
      · rw [heEdge_apply, ← hlab, if_pos rfl, one_smul, Equiv.symm_apply_apply]
        rfl
      · intro y _ hy
        rw [heEdge_apply, ← hlab, if_neg hy, zero_smul]
      · intro hy; exact absurd (Finset.mem_univ _) hy
    change PiTensorProduct.map g (edgeTensor K u v (a * b)).t =
      interchange (edgeTensor K u v a).t (edgeTensor K u v b).t
    rw [edgeTensor_t_eq' u v huv, edgeTensor_t_eq' u v huv, edgeTensor_t_eq' u v huv]
    rw [map_sum, hsum_inter]
    refine (Fintype.sum_equiv finProdFinEquiv _ _ fun p => ?_).symm
    rw [interchange_tprod', PiTensorProduct.map_tprod]
    congr 1; funext d; exact (hg_single d p.1 p.2).symm

private lemma edgeTensor_mono {K : Type u} [Field K] {k a b : ℕ}
    (u v : Fin k) (huv : u ≠ v) (hab : a ≤ b) :
    TensorObj.Restrict (edgeTensor K u v a) (edgeTensor K u v b) := by
  let emb : ∀ d : Fin k,
      ((j : Fin k) → Fin (edgeDim u v a d j)) →
        ((j : Fin k) → Fin (edgeDim u v b d j)) := fun d p j =>
    if h1 : d = u ∧ j = v then ⟨(p j).1, by
      have ha : edgeDim u v a d j = a := by dsimp [edgeDim]; rw [if_pos (.inl h1)]
      have hb : edgeDim u v b d j = b := by dsimp [edgeDim]; rw [if_pos (.inl h1)]
      have hp : (p j).1 < a := Nat.lt_of_lt_of_eq (p j).2 ha
      omega⟩
    else if h2 : d = v ∧ j = u then ⟨(p j).1, by
      have ha : edgeDim u v a d j = a := by dsimp [edgeDim]; rw [if_pos (.inr h2)]
      have hb : edgeDim u v b d j = b := by dsimp [edgeDim]; rw [if_pos (.inr h2)]
      have hp : (p j).1 < a := Nat.lt_of_lt_of_eq (p j).2 ha
      omega⟩
    else ⟨0, by simp [edgeDim, h1, h2]⟩
  have hemb_inj : ∀ d, Function.Injective (emb d) := fun d p₁ p₂ h => by
    funext j; ext
    have hj := congrArg Fin.val (congrFun h j)
    dsimp only [emb] at hj
    by_cases h1 : d = u ∧ j = v
    · rw [dif_pos h1, dif_pos h1] at hj; exact hj
    · by_cases h2 : d = v ∧ j = u
      · rw [dif_neg h1, dif_pos h2, dif_neg h1, dif_pos h2] at hj; exact hj
      · have hdim : edgeDim u v a d j = 1 := by simp [edgeDim, h1, h2]
        have ha1 := (p₁ j).2; have ha2 := (p₂ j).2; omega
  have hemb_lab : ∀ (d : Fin k) (c : Fin a),
      emb d (edgeLab' u v c d) = edgeLab' u v ⟨c.1, lt_of_lt_of_le c.2 hab⟩ d := fun d c => by
    funext j; ext
    dsimp [emb, edgeLab']
    split_ifs <;> rfl
  let f : ∀ d : Fin k, (edgeTensor K u v b).V d →ₗ[K] (edgeTensor K u v a).V d := fun d =>
    { toFun := fun g p => g (emb d p)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨f, ?_⟩
  rw [edgeTensor_t_eq' u v huv, edgeTensor_t_eq' u v huv, map_sum]
  let incl : Fin a ↪ Fin b := ⟨fun c => ⟨c.1, lt_of_lt_of_le c.2 hab⟩,
    fun c₁ c₂ h => Fin.ext (congrArg (Fin.val : Fin b → ℕ) h)⟩
  rw [← Finset.sum_subset (s₁ := Finset.univ.map incl) (Finset.subset_univ _)]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [PiTensorProduct.map_tprod]
    congr 1; funext d; funext p
    change (Pi.single (edgeLab' u v ⟨c.1, lt_of_lt_of_le c.2 hab⟩ d) (1 : K) :
        ((j : Fin k) → Fin (edgeDim u v b d j)) → K) (emb d p) =
      (Pi.single (edgeLab' u v c d) (1 : K) :
        ((j : Fin k) → Fin (edgeDim u v a d j)) → K) p
    rw [← hemb_lab d c, Pi.single_apply, Pi.single_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hemb_inj d h1) h2
    · exact absurd (congrArg (emb d) h2) h1
    · rfl
  · intro c _ hnot
    have hc_not : ∀ c' : Fin a, c'.1 ≠ c.1 := fun c' h => hnot <|
      Finset.mem_map.mpr ⟨c', Finset.mem_univ _, Fin.ext h⟩
    have hkill : f u (eEdge' u v c u) = 0 := by
      funext p
      change (Pi.single (edgeLab' u v c u) (1 : K) :
          ((j : Fin k) → Fin (edgeDim u v b u j)) → K) (emb u p) = 0
      rw [Pi.single_eq_of_ne]
      intro h
      have hv := congrArg Fin.val (congrFun h v)
      dsimp [emb, edgeLab'] at hv
      rw [dif_pos ⟨rfl, rfl⟩, dif_pos ⟨rfl, rfl⟩] at hv
      exact hc_not ⟨(p v).1, by
        have ha : edgeDim u v a u v = a := by dsimp [edgeDim]; rw [if_pos (.inl ⟨rfl, rfl⟩)]
        exact Nat.lt_of_lt_of_eq (p v).2 ha⟩ hv
    rw [PiTensorProduct.map_tprod]
    exact (PiTensorProduct.tprod K).map_coord_zero u hkill

private lemma specWeight_bounds {K : Type u} [Field K] {k : ℕ} (hk : 1 < k)
    (φ : Spec K k hk) {u v : Fin k} (huv : u ≠ v) :
    0 ≤ specWeight φ u v ∧ specWeight φ u v ≤ 1 := by
  dsimp only [specWeight]
  rw [if_neg huv]
  have h1 : TensorQ.le (1 : TensorQ K k) (TensorQ.toQ (edgeTensor K u v 2)) := by
    rw [← edgeTensor_one_equiv (K := K) u v huv, TensorQ.le_toQ]
    exact edgeTensor_mono u v huv (by omega)
  have h2 : TensorQ.le (TensorQ.toQ (edgeTensor K u v 2)) (2 : TensorQ K k) := by
    change TensorQ.le (TensorQ.toQ (edgeTensor K u v 2)) ((2 : ℕ) : TensorQ K k)
    rw [TensorQ.natCast_eq, TensorQ.le_toQ]
    exact edgeTensor_le_diagObj u v huv
  have hφ1 : (1 : ℝ) ≤ φ (TensorQ.toQ (edgeTensor K u v 2)) := by
    have hm := φ.monotone' h1
    change φ (1 : TensorQ K k) ≤ φ (TensorQ.toQ (edgeTensor K u v 2)) at hm
    rwa [map_one] at hm
  have hφ2 : φ (TensorQ.toQ (edgeTensor K u v 2)) ≤ 2 := by
    have hm := φ.monotone' h2
    change φ (TensorQ.toQ (edgeTensor K u v 2)) ≤ φ ((2 : ℕ) : TensorQ K k) at hm
    rwa [map_natCast] at hm
  constructor
  · exact Real.logb_nonneg (by norm_num) hφ1
  · rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith)]
    simpa using hφ2

private lemma spec_edgeTensor_pow {K : Type u} [Field K] {k : ℕ} (hk : 1 < k)
    (φ : Spec K k hk) {u v : Fin k} (huv : u ≠ v) {q : ℕ} (hq : 0 < q) :
    φ (TensorQ.toQ (edgeTensor K u v q)) = (q : ℝ) ^ specWeight φ u v := by
  set p_wt := specWeight φ u v
  have hp_def : (2 : ℝ) ^ p_wt = φ (TensorQ.toQ (edgeTensor K u v 2)) := by
    dsimp [p_wt, specWeight]
    rw [if_neg huv]
    have h1 : TensorQ.le (1 : TensorQ K k) (TensorQ.toQ (edgeTensor K u v 2)) := by
      rw [← edgeTensor_one_equiv (K := K) u v huv, TensorQ.le_toQ]
      exact edgeTensor_mono u v huv (by omega)
    have hφ1 : (0 : ℝ) < φ (TensorQ.toQ (edgeTensor K u v 2)) := by
      have hm := φ.monotone' h1
      change φ (1 : TensorQ K k) ≤ φ (TensorQ.toQ (edgeTensor K u v 2)) at hm
      rw [map_one] at hm
      linarith
    exact Real.rpow_logb (by norm_num) (by norm_num) hφ1
  have h_pow_edge : ∀ (a r : ℕ),
      TensorQ.toQ (edgeTensor K u v (a ^ r)) = (TensorQ.toQ (edgeTensor K u v a)) ^ r := by
    intro a r
    induction r with
    | zero => simp [edgeTensor_one_equiv u v huv]
    | succ r ih => rw [pow_succ, edgeTensor_mul_equiv u v huv, ih, pow_succ]
  have hp_pow : ∀ n : ℕ, ((2 : ℝ) ^ p_wt) ^ n = ((2 : ℝ) ^ n) ^ p_wt := fun n => by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ p_wt) n, ← Real.rpow_mul (by positivity),
      mul_comm p_wt (n : ℝ), Real.rpow_mul (by positivity), Real.rpow_natCast]
  have hφ_pow_lo : ∀ r : ℕ, 1 ≤ r →
      ((q : ℝ) ^ r / 2) ^ p_wt ≤ (φ (TensorQ.toQ (edgeTensor K u v q))) ^ r := by
    intro r _
    set m := Nat.log 2 (q ^ r)
    have hqr_pos : 0 < q ^ r := Nat.pow_pos hq
    have hm_le : 2 ^ m ≤ q ^ r := Nat.pow_log_le_self 2 hqr_pos.ne'
    have hlt_m : q ^ r < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by omega) (q ^ r)
    have h2m_le : TensorQ.le (TensorQ.toQ (edgeTensor K u v (2 ^ m)))
        (TensorQ.toQ (edgeTensor K u v (q ^ r))) := by
      rw [TensorQ.le_toQ]; exact edgeTensor_mono u v huv hm_le
    have hφm := φ.monotone' h2m_le
    change φ (TensorQ.toQ (edgeTensor K u v (2 ^ m))) ≤ φ (TensorQ.toQ (edgeTensor K u v (q ^ r))) at hφm
    rw [h_pow_edge 2 m, h_pow_edge q r, map_pow, map_pow, ← hp_def, hp_pow] at hφm
    have hp_nn : 0 ≤ p_wt := (specWeight_bounds hk φ huv).1
    have hdiv_le : (q : ℝ) ^ r / 2 ≤ (2 : ℝ) ^ m := by
      have h1 : ((q ^ r : ℕ) : ℝ) ≤ (2 ^ (m + 1) : ℕ) := by exact_mod_cast hlt_m.le
      push_cast at h1
      rw [pow_succ] at h1
      linarith
    exact (Real.rpow_le_rpow (by positivity) hdiv_le hp_nn).trans hφm
  have hφ_pow_hi : ∀ r : ℕ, 1 ≤ r →
      (φ (TensorQ.toQ (edgeTensor K u v q))) ^ r ≤ (2 * (q : ℝ) ^ r) ^ p_wt := by
    intro r _
    set m := Nat.log 2 (q ^ r)
    have hqr_pos : 0 < q ^ r := Nat.pow_pos hq
    have hm_le : 2 ^ m ≤ q ^ r := Nat.pow_log_le_self 2 hqr_pos.ne'
    have hlt_m : q ^ r < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by omega) (q ^ r)
    have h2m_ge : TensorQ.le (TensorQ.toQ (edgeTensor K u v (q ^ r)))
        (TensorQ.toQ (edgeTensor K u v (2 ^ (m + 1)))) := by
      rw [TensorQ.le_toQ]; exact edgeTensor_mono u v huv hlt_m.le
    have hφm := φ.monotone' h2m_ge
    change φ (TensorQ.toQ (edgeTensor K u v (q ^ r))) ≤ φ (TensorQ.toQ (edgeTensor K u v (2 ^ (m + 1)))) at hφm
    rw [h_pow_edge q r, h_pow_edge 2 (m + 1), map_pow, map_pow, ← hp_def, hp_pow] at hφm
    have hp_nn : 0 ≤ p_wt := (specWeight_bounds hk φ huv).1
    have hle_mul : ((2 : ℝ) ^ (m + 1)) ≤ 2 * (q : ℝ) ^ r := by
      have h1 : ((2 ^ m : ℕ) : ℝ) ≤ ((q ^ r : ℕ) : ℝ) := by exact_mod_cast hm_le
      push_cast at h1
      rw [pow_succ]
      linarith
    exact hφm.trans (Real.rpow_le_rpow (by positivity) hle_mul hp_nn)
  have hφ_nn : 0 ≤ φ (TensorQ.toQ (edgeTensor K u v q)) := MME.AsymptoticSpectrumPoint.nonneg φ _
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hp_nn : 0 ≤ p_wt := (specWeight_bounds hk φ huv).1
  have hr_lo : ∀ r : ℕ, 1 ≤ r →
      ((2 : ℝ)⁻¹) ^ (p_wt / (r : ℝ)) * (q : ℝ) ^ p_wt ≤ φ (TensorQ.toQ (edgeTensor K u v q)) := by
    intro r hr
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hrpow := Real.rpow_le_rpow (by positivity) (hφ_pow_lo r hr) (inv_nonneg.mpr hrpos.le)
    rw [← Real.rpow_natCast (φ _), ← Real.rpow_mul hφ_nn, mul_inv_cancel₀ hrpos.ne',
      Real.rpow_one] at hrpow
    have h1 : (((q : ℝ) ^ r / 2) ^ p_wt) ^ (r : ℝ)⁻¹ =
        ((2 : ℝ)⁻¹) ^ (p_wt / (r : ℝ)) * (q : ℝ) ^ p_wt := by
      rw [div_eq_mul_inv ((q : ℝ) ^ r) 2, mul_comm ((q : ℝ) ^ r) (2 : ℝ)⁻¹,
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast (q : ℝ) r, ← Real.rpow_mul hqR_pos.le]
      congr 1; field_simp
    rw [h1] at hrpow
    exact hrpow
  have hr_hi : ∀ r : ℕ, 1 ≤ r →
      φ (TensorQ.toQ (edgeTensor K u v q)) ≤ (2 : ℝ) ^ (p_wt / (r : ℝ)) * (q : ℝ) ^ p_wt := by
    intro r hr
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hrpow := Real.rpow_le_rpow (pow_nonneg hφ_nn r) (hφ_pow_hi r hr) (inv_nonneg.mpr hrpos.le)
    rw [← Real.rpow_natCast (φ _), ← Real.rpow_mul hφ_nn, mul_inv_cancel₀ hrpos.ne',
      Real.rpow_one] at hrpow
    have h1 : ((2 * (q : ℝ) ^ r) ^ p_wt) ^ (r : ℝ)⁻¹ =
        (2 : ℝ) ^ (p_wt / (r : ℝ)) * (q : ℝ) ^ p_wt := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast (q : ℝ) r, ← Real.rpow_mul hqR_pos.le]
      congr 1
      congr 1; field_simp
    rw [h1] at hrpow
    exact hrpow
  have ht_lo : Tendsto (fun r : ℕ => ((2 : ℝ)⁻¹) ^ (p_wt / (r : ℝ)) * (q : ℝ) ^ p_wt)
      atTop (nhds ((q : ℝ) ^ p_wt)) := by
    have h0 : Tendsto (fun r : ℕ => p_wt / (r : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h1 := ((Real.continuousAt_const_rpow (by norm_num : (2 : ℝ)⁻¹ ≠ 0)).tendsto.comp h0).mul
      (tendsto_const_nhds (x := (q : ℝ) ^ p_wt))
    simpa using h1
  have ht_hi : Tendsto (fun r : ℕ => (2 : ℝ) ^ (p_wt / (r : ℝ)) * (q : ℝ) ^ p_wt)
      atTop (nhds ((q : ℝ) ^ p_wt)) := by
    have h0 : Tendsto (fun r : ℕ => p_wt / (r : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h1 := ((Real.continuousAt_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp h0).mul
      (tendsto_const_nhds (x := (q : ℝ) ^ p_wt))
    simpa using h1
  exact le_antisymm
    (ge_of_tendsto ht_hi (eventually_atTop.mpr ⟨1, hr_hi⟩))
    (le_of_tendsto ht_lo (eventually_atTop.mpr ⟨1, hr_lo⟩))

/-! ### 3. `kronList`, `kronListT`, `kronMap`, and `IsAlignedPartialSum` on Word Powers -/

noncomputable def kronList {K : Type u} [Field K] {k : ℕ} :
    ∀ {N : ℕ} (_T : Fin N → TensorObj K k), TensorObj K k
  | 0, _ => TensorObj.oneObj
  | 1, T => T 0
  | _ + 2, T => TensorObj.kron (T 0) (kronList (fun r => T r.succ))

lemma toQ_kronList {K : Type u} [Field K] {k : ℕ} :
    ∀ {N : ℕ} (T : Fin N → TensorObj K k),
      TensorQ.toQ (kronList T) = ∏ r : Fin N, TensorQ.toQ (T r)
  | 0, _ => by simp [kronList]
  | 1, T => by simp [kronList]
  | _ + 2, T => by
    dsimp only [kronList]
    rw [TensorQ.toQ_kron, toQ_kronList (fun r => T r.succ)]
    exact (Fin.prod_univ_succ (fun r => TensorQ.toQ (T r))).symm

noncomputable def kronListT {K : Type u} [Field K] {k : ℕ} :
    ∀ {N : ℕ} (T : Fin N → TensorObj K k),
      (∀ r : Fin N, PiTensorProduct K (T r).V) → PiTensorProduct K (kronList T).V
  | 0, _, _ => TensorObj.oneObj.t
  | 1, _, ts => ts 0
  | _ + 2, T, ts => interchange (ts 0) (kronListT (fun r => T r.succ) (fun r => ts r.succ))

lemma kronList_t_eq {K : Type u} [Field K] {k : ℕ} :
    ∀ {N : ℕ} (T : Fin N → TensorObj K k),
      (kronList T).t = kronListT T (fun r => (T r).t)
  | 0, _ => rfl
  | 1, _ => rfl
  | _ + 2, T => by
    dsimp only [kronList, TensorObj.kron, kronListT]
    rw [kronList_t_eq (fun r => T r.succ)]

lemma kronListT_sum {K : Type u} [Field K] {k : ℕ} :
    ∀ {N : ℕ} (T : Fin N → TensorObj K k) {ι : Fin N → Type*} [∀ r, Fintype (ι r)]
      (ts : ∀ r : Fin N, ι r → PiTensorProduct K (T r).V),
      kronListT T (fun r => ∑ i : ι r, ts r i) =
        ∑ f : (∀ r : Fin N, ι r), kronListT T (fun r => ts r (f r))
  | 0, _, _, _, _ => by
    simp only [kronListT]
    symm; exact Finset.sum_singleton _ _
  | 1, _, ι, _, ts => by
    simp only [kronListT]
    let e : (∀ r : Fin 1, ι r) ≃ ι 0 := ⟨fun f => f 0, fun x r => by obtain rfl := Fin.eq_zero r; exact x,
      fun f => funext fun r => by obtain rfl := Fin.eq_zero r; rfl, fun _ => rfl⟩
    exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm
  | N + 2, T, ι, _, ts => by
    dsimp only [kronListT]
    rw [map_sum, LinearMap.sum_apply]
    simp_rw [kronListT_sum (fun r => T r.succ), map_sum]
    let e : (ι 0 × (∀ r : Fin (N + 1), ι r.succ)) ≃ (∀ r : Fin (N + 2), ι r) :=
      ⟨fun p => Fin.cons p.1 p.2, fun f => (f 0, fun r => f r.succ),
       fun ⟨a, b⟩ => Prod.ext rfl (funext fun r => by simp),
       fun f => funext fun r => Fin.cases rfl (fun _ => rfl) r⟩
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv e _ _ fun ⟨a, b⟩ => rfl

noncomputable def kronMap {K : Type u} [Field K] {k : ℕ} :
    ∀ {N : ℕ} {T₁ T₂ : Fin N → TensorObj K k}
      (_f : ∀ r : Fin N, ∀ d : Fin k, (T₁ r).V d →ₗ[K] (T₂ r).V d) (d : Fin k),
      (kronList T₁).V d →ₗ[K] (kronList T₂).V d
  | 0, _, _, _, _ => LinearMap.id
  | 1, _, _, f, d => f 0 d
  | _ + 2, _, _, f, d =>
    TensorProduct.map (f 0 d) (kronMap (fun r => f r.succ) d)

lemma kronMap_kronListT {K : Type u} [Field K] {k : ℕ} :
    ∀ {N : ℕ} {T₁ T₂ : Fin N → TensorObj K k}
      (f : ∀ r : Fin N, ∀ d : Fin k, (T₁ r).V d →ₗ[K] (T₂ r).V d)
      (ts : ∀ r : Fin N, PiTensorProduct K (T₁ r).V),
      PiTensorProduct.map (kronMap f) (kronListT T₁ ts) =
        kronListT T₂ (fun r => PiTensorProduct.map (f r) (ts r))
  | 0, _, _, _, _ => by
    change PiTensorProduct.map (fun _ => LinearMap.id) TensorObj.oneObj.t = TensorObj.oneObj.t
    rw [PiTensorProduct.map_id, LinearMap.id_apply]
  | 1, _, _, _, _ => rfl
  | _ + 2, T₁, T₂, f, ts => by
    dsimp only [kronListT]
    have hinter : ∀ (f₁ : ∀ d, (T₁ 0).V d →ₗ[K] (T₂ 0).V d)
        (f₂ : ∀ d, (kronList (fun r => T₁ r.succ)).V d →ₗ[K]
          (kronList (fun r => T₂ r.succ)).V d)
        (t₁ : PiTensorProduct K (T₁ 0).V)
        (t₂ : PiTensorProduct K (kronList (fun r => T₁ r.succ)).V),
        PiTensorProduct.map (fun d => TensorProduct.map (f₁ d) (f₂ d)) (interchange t₁ t₂) =
          interchange (PiTensorProduct.map f₁ t₁) (PiTensorProduct.map f₂ t₂) := by
      intro f₁ f₂ t₁ t₂
      induction t₁ using PiTensorProduct.induction_on with
      | smul_tprod c₁ v₁ =>
        induction t₂ using PiTensorProduct.induction_on with
        | smul_tprod c₂ v₂ =>
          have h1 : interchange (tprod K v₁) (tprod K v₂) = tprod K fun i => v₁ i ⊗ₜ[K] v₂ i := by
            simp [interchange, interchangeOuter, interchangeInner]
          have h2 : interchange (tprod K fun i => (f₁ i) (v₁ i)) (tprod K fun i => (f₂ i) (v₂ i)) =
              tprod K fun i => (f₁ i) (v₁ i) ⊗ₜ[K] (f₂ i) (v₂ i) := by
            simp [interchange, interchangeOuter, interchangeInner]
          simp only [map_smul, LinearMap.smul_apply, h1, PiTensorProduct.map_tprod, h2,
            TensorProduct.map_tmul]
        | add x y ihx ihy => simp only [map_add, ihx, ihy]
      | add x y ihx ihy => simp only [map_add, LinearMap.add_apply, ihx, ihy]
    erw [hinter (f 0) (kronMap (fun r => f r.succ)) (ts 0) (kronListT (fun r => T₁ r.succ) (fun r => ts r.succ))]
    rw [kronMap_kronListT (fun r => f r.succ) (fun r => ts r.succ)]

lemma kronMap_bijective {K : Type u} [Field K] {k : ℕ} :
    ∀ {N : ℕ} {T₁ T₂ : Fin N → TensorObj K k}
      (f : ∀ r : Fin N, ∀ d : Fin k, (T₁ r).V d →ₗ[K] (T₂ r).V d)
      (d : Fin k) (_hf : ∀ r, Function.Bijective (f r d)),
      Function.Bijective (kronMap f d)
  | 0, _, _, _, _, _ => Function.bijective_id
  | 1, _, _, f, d, hf => hf 0
  | _ + 2, T₁, T₂, f, d, hf => by
    let e₁ : (T₁ 0).V d ≃ₗ[K] (T₂ 0).V d := LinearEquiv.ofBijective (f 0 d) (hf 0)
    let e₂ : (kronList (fun r => T₁ r.succ)).V d ≃ₗ[K] (kronList (fun r => T₂ r.succ)).V d :=
      LinearEquiv.ofBijective (kronMap (fun r => f r.succ) d)
        (kronMap_bijective (fun r => f r.succ) d (fun r => hf r.succ))
    have heq : kronMap f d = (TensorProduct.congr e₁ e₂).toLinearMap := by
      ext x; rfl
    rw [heq]
    exact (TensorProduct.congr e₁ e₂).bijective

lemma kronMap_comp {K : Type u} [Field K] {k : ℕ} :
    ∀ {N : ℕ} {T₁ T₂ T₃ : Fin N → TensorObj K k}
      (g : ∀ r, ∀ d, (T₂ r).V d →ₗ[K] (T₃ r).V d)
      (f : ∀ r, ∀ d, (T₁ r).V d →ₗ[K] (T₂ r).V d) (d : Fin k),
      (kronMap g d).comp (kronMap f d) = kronMap (fun r d' => (g r d').comp (f r d')) d
  | 0, _, _, _, _, _, _ => rfl
  | 1, _, _, _, _, _, _ => rfl
  | _ + 2, _, _, _, g, f, d => by
    dsimp only [kronMap]
    erw [← TensorProduct.map_comp, kronMap_comp (fun r => g r.succ) (fun r => f r.succ) d]

lemma kronMap_id {K : Type u} [Field K] {k : ℕ} :
    ∀ {N : ℕ} (T : Fin N → TensorObj K k) (d : Fin k),
      kronMap (fun r d' => (LinearMap.id : (T r).V d' →ₗ[K] (T r).V d')) d = LinearMap.id
  | 0, _, _ => rfl
  | 1, _, _ => rfl
  | _ + 2, T, d => by
    dsimp only [kronMap]
    erw [kronMap_id (fun r => T r.succ) d, TensorProduct.map_id]; rfl

lemma kronMap_zero_of_exists {K : Type u} [Field K] {k : ℕ} :
    ∀ {N : ℕ} {T₁ T₂ : Fin N → TensorObj K k}
      (f : ∀ r : Fin N, ∀ d : Fin k, (T₁ r).V d →ₗ[K] (T₂ r).V d) (d : Fin k)
      (_hz : ∃ r : Fin N, f r d = 0),
      kronMap f d = 0
  | 0, _, _, _, _, ⟨r, _⟩ => Fin.elim0 r
  | 1, _, _, f, d, ⟨r, hr⟩ => by
    obtain rfl := Fin.eq_zero r
    exact hr
  | _ + 2, _, _, f, d, ⟨r, hr⟩ => by
    induction r using Fin.cases with
    | zero =>
      dsimp only [kronMap]
      rw [hr, TensorProduct.map_zero_left]; rfl
    | succ r' =>
      dsimp only [kronMap]
      rw [kronMap_zero_of_exists (fun r => f r.succ) d ⟨r', hr⟩, TensorProduct.map_zero_right]; rfl

lemma kronMap_congr {K : Type u} [Field K] {k : ℕ} :
    ∀ {N : ℕ} {T₁ T₂ : Fin N → TensorObj K k}
      {f₁ f₂ : ∀ r : Fin N, ∀ d : Fin k, (T₁ r).V d →ₗ[K] (T₂ r).V d} (d : Fin k)
      (_h : ∀ r, f₁ r d = f₂ r d),
      kronMap f₁ d = kronMap f₂ d
  | 0, _, _, _, _, _, _ => rfl
  | 1, _, _, _, _, _, h => h 0
  | _ + 2, _, _, _, _, d, h => by
    dsimp only [kronMap]
    rw [h 0, kronMap_congr d (fun r => h r.succ)]

lemma kronMap_id_at {K : Type u} [Field K] {k : ℕ} {N : ℕ} (T : Fin N → TensorObj K k)
    (f : ∀ r : Fin N, ∀ d : Fin k, (T r).V d →ₗ[K] (T r).V d) (d : Fin k)
    (h : ∀ r, f r d = LinearMap.id) :
    kronMap f d = LinearMap.id :=
  (kronMap_congr d h).trans (kronMap_id T d)

lemma iSupIndep_of_proj {K : Type u} [Field K] {M : ℕ}
    {V : Type u} [AddCommGroup V] [Module K V]
    {W : Fin M → Type u} [∀ h, AddCommGroup (W h)] [∀ h, Module K (W h)]
    (g : ∀ h : Fin M, W h →ₗ[K] V) (q : ∀ h : Fin M, V →ₗ[K] W h)
    (hqg : ∀ h₁ h₂ (w : W h₁), q h₂ (g h₁ w) = if h : h₁ = h₂ then h ▸ w else 0) :
    (∀ h, Function.Injective (g h)) ∧ iSupIndep (fun h => LinearMap.range (g h)) := by
  have hinj : ∀ h, Function.Injective (g h) := fun h w₁ w₂ heq => by
    have h1 := congrArg (q h) heq
    rw [hqg h h w₁, hqg h h w₂, dif_pos rfl, dif_pos rfl] at h1
    exact h1
  refine ⟨hinj, iSupIndep_def.mpr fun i => ?_⟩
  rw [disjoint_iff]
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_bot]
  constructor
  · rintro ⟨⟨w, rfl⟩, hxU⟩
    have hker : (⨆ j ≠ i, LinearMap.range (g j)) ≤ LinearMap.ker (q i) := by
      refine iSup₂_le fun j hji => ?_
      rintro _ ⟨w', rfl⟩
      rw [LinearMap.mem_ker, hqg j i w', dif_neg hji]
    have hq0 : q i (g i w) = 0 := LinearMap.mem_ker.mp (hker hxU)
    rw [hqg i i w, dif_pos rfl] at hq0
    change w = 0 at hq0
    rw [hq0, map_zero]
  · rintro rfl
    exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩

/-! ### 4. Main Entropy Inequality (`corollary_3_5`) -/

theorem corollary_3_5 {K : Type u} [Field K] {k s : ℕ} (hk : 1 < k) (hs : 1 ≤ s)
    (A : TensorObj K k) (B : Fin s → TensorObj K k) (hAB : IsAlignedPartialSum A B)
    (hB : ∀ h, (B h).t ≠ 0) (φ : Spec K k hk) (θ : Fin s → ℝ) (hθ0 : ∀ h, 0 ≤ θ h)
    (hθ1 : ∑ h, θ h = 1) :
    Real.exp (specWeight φ ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩ * ∑ h, Real.negMulLog (θ h)) *
        ∏ h, φ (TensorQ.toQ (B h)) ^ θ h ≤ φ (TensorQ.toQ A) := by
  let u : Fin k := ⟨k - 2, by omega⟩
  let v : Fin k := ⟨k - 1, by omega⟩
  have huv : u ≠ v := fun h => by
    have := congrArg Fin.val h; dsimp [u, v] at this; omega
  set p_wt := specWeight φ u v
  have hp_nn : 0 ≤ p_wt := (specWeight_bounds hk φ huv).1
  have hφB_ge1 : ∀ i : Fin s, 1 ≤ φ (TensorQ.toQ (B i)) := fun i =>
    spec_apply_ge_one_of_t_ne_zero hk φ (B i) (hB i)
  have hφB_pos : ∀ i : Fin s, 0 < φ (TensorQ.toQ (B i)) := fun i => by linarith [hφB_ge1 i]
  obtain ⟨f, hbij, hinj_ind, hAt⟩ := hAB
  obtain ⟨π_u, hπ_u⟩ := GTCP34Sol.exists_proj_of_iSupIndep (fun h => f h u)
    (hinj_ind u (by dsimp [u]; omega)).1 (hinj_ind u (by dsimp [u]; omega)).2
  obtain ⟨π_v, hπ_v⟩ := GTCP34Sol.exists_proj_of_iSupIndep (fun h => f h v)
    (hinj_ind v (by dsimp [v]; omega)).1 (hinj_ind v (by dsimp [v]; omega)).2
  have hfinite_counts : ∀ {N : ℕ} (hN : 1 ≤ N) (c : Fin s → ℕ) (_hc_sum : ∑ i : Fin s, c i = N),
      let θ_c : Fin s → ℝ := fun i => (c i : ℝ) / (N : ℝ)
      (((k - 1 : ℕ) : ℝ)) ^ (-(1 / (N : ℝ))) *
          ((((N + 1 : ℕ) : ℝ) ^ s) ^ (-(p_wt / (N : ℝ)))) *
          Real.exp (p_wt * ∑ i, Real.negMulLog (θ_c i)) *
          (∏ i : Fin s, (φ (TensorQ.toQ (B i))) ^ (θ_c i)) ≤
        φ (TensorQ.toQ A) := by
    intro N hN c hc_sum θ_c
    set W_N : Finset (Fin N → Fin s) :=
      Finset.univ.filter fun w => ∀ i : Fin s, (Finset.univ.filter fun r => w r = i).card = c i
    obtain ⟨hM_pos, hM_bound⟩ := sectorWords_card_ge hs N c hc_sum
    change 1 ≤ W_N.card at hM_pos
    set M_N := W_N.card
    classical
    let wOf : Fin M_N ≃ {w : Fin N → Fin s // w ∈ W_N} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe W_N)).symm
    let T_block : Fin M_N → TensorObj K k := fun h => kronList (fun r => B ((wOf h).1 r))
    let P_N : TensorObj K k := kronList (fun _ : Fin N => A)
    let g : ∀ h : Fin M_N, ∀ d : Fin k, (T_block h).V d →ₗ[K] P_N.V d :=
      fun h d => kronMap (fun r d' => f ((wOf h).1 r) d') d
    let π_u_leg : ∀ i : Fin s, ∀ d : Fin k, A.V d →ₗ[K] (B i).V d :=
      fun i d => if hd : d = u then hd ▸ π_u i else 0
    let π_v_leg : ∀ i : Fin s, ∀ d : Fin k, A.V d →ₗ[K] (B i).V d :=
      fun i d => if hd : d = v then hd ▸ π_v i else 0
    let P_W : P_N.V u →ₗ[K] P_N.V u :=
      ∑ h : Fin M_N, (g h u).comp (kronMap (fun r d' => π_u_leg ((wOf h).1 r) d') u)
    let projU : ∀ d : Fin k, P_N.V d →ₗ[K] P_N.V d :=
      fun d => if hd : d = u then hd ▸ P_W else LinearMap.id
    let A_N : TensorObj K k :=
      { V := P_N.V
        acg := P_N.acg
        mod := P_N.mod
        fin := P_N.fin
        t := PiTensorProduct.map projU P_N.t }
    have hAN_le_PN : TensorObj.Restrict A_N P_N := ⟨projU, rfl⟩
    have hAN_aligned : IsAlignedPartialSum A_N T_block := by
      refine ⟨g, ?_, ?_, ?_⟩
      · intro h d hd
        exact kronMap_bijective _ d fun r => hbij ((wOf h).1 r) d hd
      · intro d hd
        rcases eq_or_lt_of_le hd with hdu_val | hdv_val
        · have hdu : d = u := Fin.ext (by dsimp [u]; omega)
          subst hdu
          let q : ∀ h : Fin M_N, P_N.V u →ₗ[K] (T_block h).V u :=
            fun h => kronMap (fun r d' => π_u_leg ((wOf h).1 r) d') u
          refine iSupIndep_of_proj (fun h => g h u) q fun h₁ h₂ w => ?_
          dsimp only [q, g]
          change ((kronMap (fun r d' => π_u_leg ((wOf h₂).1 r) d') u).comp
            (kronMap (fun r d' => f ((wOf h₁).1 r) d') u)) w = _
          rw [kronMap_comp]
          by_cases heq : h₁ = h₂
          · subst heq
            have hcomp_id : kronMap (fun r d' => (π_u_leg ((wOf h₁).1 r) d').comp (f ((wOf h₁).1 r) d')) u =
                LinearMap.id := by
              refine kronMap_id_at (fun r => B ((wOf h₁).1 r)) _ u fun r => ?_
              ext x
              simp only [π_u_leg, dif_pos rfl, LinearMap.comp_apply, LinearMap.id_apply, hπ_u]
              simp
            rw [hcomp_id, LinearMap.id_apply, dif_pos rfl]
          · have hne_w : (wOf h₁).1 ≠ (wOf h₂).1 := fun h => heq (wOf.injective (Subtype.ext h))
            have hex_r : ∃ r : Fin N, (wOf h₁).1 r ≠ (wOf h₂).1 r := by
              by_contra hall; push Not at hall; exact hne_w (funext hall)
            obtain ⟨r₀, hr₀⟩ := hex_r
            have hzero : kronMap (fun r (d' : Fin k) =>
                (π_u_leg ((wOf h₂).1 r) d').comp (f ((wOf h₁).1 r) d')) u = 0 := by
              refine kronMap_zero_of_exists _ u ⟨r₀, ?_⟩
              ext x; simp [π_u_leg, hπ_u, hr₀]
            rw [hzero, LinearMap.zero_apply, dif_neg heq]
        · have hdv : d = v := Fin.ext (by have := d.2; dsimp [v]; omega)
          subst hdv
          let q : ∀ h : Fin M_N, P_N.V v →ₗ[K] (T_block h).V v :=
            fun h => kronMap (fun r d' => π_v_leg ((wOf h).1 r) d') v
          refine iSupIndep_of_proj (fun h => g h v) q fun h₁ h₂ w => ?_
          dsimp only [q, g]
          change ((kronMap (fun r d' => π_v_leg ((wOf h₂).1 r) d') v).comp
            (kronMap (fun r d' => f ((wOf h₁).1 r) d') v)) w = _
          rw [kronMap_comp]
          by_cases heq : h₁ = h₂
          · subst heq
            have hcomp_id : kronMap (fun r d' => (π_v_leg ((wOf h₁).1 r) d').comp (f ((wOf h₁).1 r) d')) v =
                LinearMap.id := by
              refine kronMap_id_at (fun r => B ((wOf h₁).1 r)) _ v fun r => ?_
              ext x
              simp only [π_v_leg, dif_pos rfl, LinearMap.comp_apply, LinearMap.id_apply, hπ_v]
              simp
            rw [hcomp_id, LinearMap.id_apply, dif_pos rfl]
          · have hne_w : (wOf h₁).1 ≠ (wOf h₂).1 := fun h => heq (wOf.injective (Subtype.ext h))
            have hex_r : ∃ r : Fin N, (wOf h₁).1 r ≠ (wOf h₂).1 r := by
              by_contra hall; push Not at hall; exact hne_w (funext hall)
            obtain ⟨r₀, hr₀⟩ := hex_r
            have hzero : kronMap (fun r (d' : Fin k) =>
                (π_v_leg ((wOf h₂).1 r) d').comp (f ((wOf h₁).1 r) d')) v = 0 := by
              refine kronMap_zero_of_exists _ v ⟨r₀, ?_⟩
              ext x; simp [π_v_leg, hπ_v, hr₀]
            rw [hzero, LinearMap.zero_apply, dif_neg heq]
      · dsimp only [A_N]
        have hPN_t : P_N.t = ∑ w : Fin N → Fin s,
            PiTensorProduct.map (kronMap (fun r d' => f (w r) d')) (kronList (fun r => B (w r))).t := by
          dsimp only [P_N]
          rw [kronList_t_eq]
          conv_lhs =>
            arg 2; ext r; rw [hAt]
          rw [kronListT_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [kronList_t_eq, kronMap_kronListT]
        rw [hPN_t, map_sum]
        have hterm_w : ∀ w : Fin N → Fin s,
            PiTensorProduct.map projU
              (PiTensorProduct.map (kronMap (fun r d' => f (w r) d')) (kronList (fun r => B (w r))).t) =
            if hw : w ∈ W_N then
              PiTensorProduct.map (g (wOf.symm ⟨w, hw⟩)) (T_block (wOf.symm ⟨w, hw⟩)).t
            else 0 := fun w => by
          rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
          have hcomp_d : ∀ d : Fin k,
              (projU d).comp (kronMap (fun r d' => f (w r) d') d) =
              if w ∈ W_N then kronMap (fun r d' => f (w r) d') d
              else if d = u then 0 else kronMap (fun r d' => f (w r) d') d := fun d => by
            by_cases hdu : d = u
            · subst hdu
              dsimp only [projU]
              rw [dif_pos rfl]
              dsimp only [P_W]
              have hsum_comp :
                  (∑ h : Fin M_N, (g h u).comp (kronMap (fun r d' => π_u_leg ((wOf h).1 r) d') u)).comp
                    (kronMap (fun r d' => f (w r) d') u) =
                  ∑ h : Fin M_N,
                    ((g h u).comp (kronMap (fun r d' => π_u_leg ((wOf h).1 r) d') u)).comp
                      (kronMap (fun r d' => f (w r) d') u) := by
                ext x; simp only [LinearMap.comp_apply, LinearMap.sum_apply]
              rw [hsum_comp]
              have hterm_h : ∀ h : Fin M_N,
                  ((g h u).comp (kronMap (fun r d' => π_u_leg ((wOf h).1 r) d') u)).comp
                    (kronMap (fun r d' => f (w r) d') u) =
                  if (wOf h).1 = w then kronMap (fun r d' => f (w r) d') u else 0 := fun h => by
                rw [LinearMap.comp_assoc, kronMap_comp]
                by_cases hw : (wOf h).1 = w
                · subst hw
                  rw [if_pos rfl]
                  have hcomp_id : kronMap (fun r d' => (π_u_leg ((wOf h).1 r) d').comp (f ((wOf h).1 r) d')) u =
                      LinearMap.id := by
                    refine kronMap_id_at (fun r => B ((wOf h).1 r)) _ u fun r => ?_
                    ext x
                    simp only [π_u_leg, dif_pos rfl, LinearMap.comp_apply, LinearMap.id_apply, hπ_u]
                    simp
                  rw [hcomp_id, LinearMap.comp_id]
                · rw [if_neg hw]
                  have hex_r : ∃ r : Fin N, w r ≠ (wOf h).1 r := by
                    by_contra hall; push Not at hall; exact hw (funext hall).symm
                  obtain ⟨r₀, hr₀⟩ := hex_r
                  have hzero : kronMap (fun r (d' : Fin k) => (π_u_leg ((wOf h).1 r) d').comp (f (w r) d')) u = 0 := by
                    refine kronMap_zero_of_exists _ u ⟨r₀, ?_⟩
                    ext x; simp [π_u_leg, hπ_u, hr₀]
                  rw [hzero, LinearMap.comp_zero]
              rw [Finset.sum_congr rfl fun h _ => hterm_h h]
              by_cases hw : w ∈ W_N
              · rw [if_pos hw]
                let hStar : Fin M_N := wOf.symm ⟨w, hw⟩
                rw [← Finset.sum_subset (s₁ := {hStar}) (Finset.singleton_subset_iff.mpr (Finset.mem_univ hStar))]
                · rw [Finset.sum_singleton, if_pos (congrArg Subtype.val (wOf.apply_symm_apply ⟨w, hw⟩))]
                · intro h _ hne
                  rw [Finset.mem_singleton] at hne
                  rw [if_neg]
                  intro heq
                  apply hne
                  exact wOf.injective (Subtype.ext (heq.trans (congrArg Subtype.val (wOf.apply_symm_apply ⟨w, hw⟩)).symm))
              · rw [if_neg hw, if_pos rfl]
                refine Finset.sum_eq_zero fun h _ => if_neg (fun heq : (wOf h).1 = w => hw (heq ▸ (wOf h).2))
            · dsimp only [projU]
              rw [dif_neg hdu, LinearMap.id_comp]
              split_ifs <;> simp
          by_cases hw : w ∈ W_N
          · rw [dif_pos hw]
            have hleft :
                (PiTensorProduct.map fun d => (projU d).comp (kronMap (fun r d' => f (w r) d') d))
                  (kronList (fun r => B (w r))).t =
                PiTensorProduct.map (kronMap (fun r d' => f (w r) d')) (kronList (fun r => B (w r))).t := by
              congr 1; congr 1; funext d
              rw [hcomp_d d, if_pos hw]
            rw [hleft]
            have hw_fun : ∀ (w₁ w₂ : Fin N → Fin s), w₁ = w₂ →
                PiTensorProduct.map (kronMap (fun r d' => f (w₁ r) d')) (kronList (fun r => B (w₁ r))).t =
                PiTensorProduct.map (kronMap (fun r d' => f (w₂ r) d')) (kronList (fun r => B (w₂ r))).t := by
              rintro w₁ _ rfl; rfl
            exact hw_fun w (wOf (wOf.symm ⟨w, hw⟩)).1
              (congrArg Subtype.val (wOf.apply_symm_apply ⟨w, hw⟩)).symm
          · rw [dif_neg hw]
            let F_kill := fun d => (projU d).comp (kronMap (fun r d' => f (w r) d') d)
            have hkill : F_kill u = 0 := by
              dsimp only [F_kill]
              rw [hcomp_d u, if_neg hw, if_pos rfl]
            clear hcomp_d
            change PiTensorProduct.map F_kill (kronList fun r => B (w r)).t = 0
            induction (kronList fun r => B (w r)).t using PiTensorProduct.induction_on with
            | smul_tprod α v =>
              rw [map_smul, PiTensorProduct.map_tprod, (PiTensorProduct.tprod K).map_coord_zero u (by
                show F_kill u (v u) = 0; rw [hkill, LinearMap.zero_apply]), smul_zero]
            | add x y ihx ihy => rw [map_add, ihx, ihy, add_zero]
        rw [Finset.sum_congr rfl fun w _ => hterm_w w]
        rw [← Finset.sum_sdiff (Finset.subset_univ W_N)]
        have hcomp0 : ∑ w ∈ Finset.univ \ W_N,
            (if hw : w ∈ W_N then
              PiTensorProduct.map (g (wOf.symm ⟨w, hw⟩)) (T_block (wOf.symm ⟨w, hw⟩)).t
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun w hw => ?_
          rw [dif_neg (Finset.mem_sdiff.mp hw).2]
        rw [hcomp0, zero_add]
        refine Finset.sum_bij (fun w hw => wOf.symm ⟨w, hw⟩) (fun _ _ => Finset.mem_univ _)
          (fun w₁ hw₁ w₂ hw₂ h => by
            have h1 := congrArg (fun x => (wOf x).1) h
            simpa using h1)
          (fun h _ => ⟨(wOf h).1, (wOf h).2, by simp⟩)
          (fun w hw => by rw [dif_pos hw])
    have hsep := GTCP34Sol.theorem_3_4 (by omega : 2 ≤ k) hM_pos A_N T_block hAN_aligned
    have hφ_sep := GTCP34Sol.degenerates_spec_le hk hsep φ
    rw [TensorQ.toQ_bigAdd, TensorQ.toQ_bigAdd, map_sum, map_sum] at hφ_sep
    have hblock_val : ∀ h : Fin M_N,
        φ (TensorQ.toQ (TensorObj.kron (T_block h) (edgeTensor K u v M_N))) =
          (∏ i : Fin s, (φ (TensorQ.toQ (B i))) ^ (c i)) * (M_N : ℝ) ^ p_wt := by
      intro h
      rw [TensorQ.toQ_kron, map_mul, spec_edgeTensor_pow hk φ huv hM_pos]
      congr 1
      dsimp [T_block]
      rw [toQ_kronList, map_prod]
      rw [← Finset.prod_fiberwise_of_maps_to (g := (wOf h).1) (fun r _ => Finset.mem_univ ((wOf h).1 r))]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hcard_i : (Finset.univ.filter fun r => (wOf h).1 r = i).card = c i :=
        (Finset.mem_filter.mp (wOf h).2).2 i
      have hconst : ∏ r ∈ Finset.univ.filter (fun r => (wOf h).1 r = i),
          φ (TensorQ.toQ (B ((wOf h).1 r))) =
          (φ (TensorQ.toQ (B i))) ^ (Finset.univ.filter fun r => (wOf h).1 r = i).card := by
        rw [← Finset.prod_const]
        exact Finset.prod_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]
      rw [hconst, hcard_i]
    dsimp only [u, v] at hblock_val
    simp_rw [hblock_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      at hφ_sep
    have hD_le : ((1 + (k - 1) * (M_N - 1) : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * (M_N : ℝ) := by
      have : 1 + (k - 1) * (M_N - 1) ≤ (k - 1) * M_N := by
        have hk1 : 1 ≤ k - 1 := by omega
        have hmul : (k - 1) * M_N = (k - 1) * (M_N - 1) + (k - 1) := by
          conv_lhs => rw [show M_N = (M_N - 1) + 1 by omega]
          rw [mul_add, mul_one]
        omega
      exact_mod_cast this
    have hφ_AN_le : φ (TensorQ.toQ A_N) ≤ (φ (TensorQ.toQ A)) ^ N := by
      have hPN_eq : TensorQ.toQ P_N = (TensorQ.toQ A) ^ N := by
        dsimp [P_N]
        rw [toQ_kronList, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← map_pow, ← hPN_eq]
      exact φ.monotone' ((TensorQ.le_toQ A_N P_N).mpr hAN_le_PN)
    have hineq_N : (M_N : ℝ) ^ p_wt * ∏ i : Fin s, (φ (TensorQ.toQ (B i))) ^ (c i) ≤
        ((k - 1 : ℕ) : ℝ) * (φ (TensorQ.toQ A)) ^ N := by
      have hMR_pos : (0 : ℝ) < (M_N : ℝ) := by exact_mod_cast hM_pos
      have h1 : (M_N : ℝ) * ((∏ i : Fin s, (φ (TensorQ.toQ (B i))) ^ (c i)) * (M_N : ℝ) ^ p_wt) ≤
          ((k - 1 : ℕ) : ℝ) * (M_N : ℝ) * (φ (TensorQ.toQ A)) ^ N := by
        calc (M_N : ℝ) * ((∏ i : Fin s, (φ (TensorQ.toQ (B i))) ^ (c i)) * (M_N : ℝ) ^ p_wt)
            ≤ ((1 + (k - 1) * (M_N - 1) : ℕ) : ℝ) * φ (TensorQ.toQ A_N) := hφ_sep
          _ ≤ (((k - 1 : ℕ) : ℝ) * (M_N : ℝ)) * (φ (TensorQ.toQ A)) ^ N :=
              mul_le_mul hD_le hφ_AN_le (MME.AsymptoticSpectrumPoint.nonneg φ _) (by positivity)
      nlinarith
    have hexp_H : Real.exp ((N : ℝ) * ∑ i, Real.negMulLog (θ_c i)) =
        ∏ i : Fin s, if c i = 0 then (1 : ℝ) else ((N : ℝ) / (c i : ℝ)) ^ (c i) := by
      have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      simp only [Real.negMulLog, Finset.mul_sum, Real.exp_sum, θ_c]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hci : c i = 0
      · simp [hci]
      · rw [if_neg hci]
        have hci_pos : (0 : ℝ) < (c i : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hci
        have harg : (N : ℝ) * (-((c i : ℝ) / (N : ℝ)) * Real.log ((c i : ℝ) / (N : ℝ))) =
            (c i : ℝ) * Real.log ((N : ℝ) / (c i : ℝ)) := by
          rw [Real.log_div hci_pos.ne' hNR_pos.ne', Real.log_div hNR_pos.ne' hci_pos.ne']
          field_simp [hNR_pos.ne']
          ring
        rw [harg, mul_comm, ← Real.rpow_def_of_pos (div_pos hNR_pos hci_pos), Real.rpow_natCast]
    rw [← hexp_H] at hM_bound
    have hMp_ge : ((((N + 1 : ℕ) : ℝ) ^ s)⁻¹ * Real.exp ((N : ℝ) * ∑ i, Real.negMulLog (θ_c i))) ^ p_wt ≤
        (M_N : ℝ) ^ p_wt :=
      Real.rpow_le_rpow (by positivity) hM_bound hp_nn
    have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    have hprod_nn : 0 ≤ ∏ i : Fin s, (φ (TensorQ.toQ (B i))) ^ (c i) :=
      Finset.prod_nonneg fun i _ => pow_nonneg (hφB_pos i).le _
    have hbase_nn :
        0 ≤ ((((N + 1 : ℕ) : ℝ) ^ s)⁻¹ * Real.exp ((N : ℝ) * ∑ i, Real.negMulLog (θ_c i))) ^ p_wt := by
      positivity
    have hdiv : (((k - 1 : ℕ) : ℝ))⁻¹ *
        (((((N + 1 : ℕ) : ℝ) ^ s)⁻¹ * Real.exp ((N : ℝ) * ∑ i, Real.negMulLog (θ_c i))) ^ p_wt *
          ∏ i : Fin s, (φ (TensorQ.toQ (B i))) ^ (c i)) ≤ (φ (TensorQ.toQ A)) ^ N := by
      have h2 := mul_le_mul_of_nonneg_right hMp_ge hprod_nn
      have h3 := h2.trans hineq_N
      rw [inv_mul_le_iff₀ hk1_pos]
      exact h3
    have hrpow := Real.rpow_le_rpow
      (mul_nonneg (by positivity) (mul_nonneg hbase_nn hprod_nn))
      hdiv (inv_nonneg.mpr hNR_pos.le)
    have hRHS : ((φ (TensorQ.toQ A)) ^ N) ^ (N : ℝ)⁻¹ = φ (TensorQ.toQ A) :=
      Real.pow_rpow_inv_natCast (MME.AsymptoticSpectrumPoint.nonneg φ _) (by omega)
    rw [hRHS] at hrpow
    refine le_trans ?_ hrpow
    rw [Real.mul_rpow (by positivity) (mul_nonneg hbase_nn hprod_nn),
      Real.mul_rpow hbase_nn hprod_nn]
    have ht1 : (((k - 1 : ℕ) : ℝ)) ^ (-(1 / (N : ℝ))) =
        ((((k - 1 : ℕ) : ℝ))⁻¹) ^ (N : ℝ)⁻¹ := by
      rw [Real.inv_rpow hk1_pos.le, ← Real.rpow_neg hk1_pos.le, one_div]
    have ht2 : ((((N + 1 : ℕ) : ℝ) ^ s) ^ (-(p_wt / (N : ℝ)))) *
        Real.exp (p_wt * ∑ i, Real.negMulLog (θ_c i)) =
        (((((N + 1 : ℕ) : ℝ) ^ s)⁻¹ * Real.exp ((N : ℝ) * ∑ i, Real.negMulLog (θ_c i))) ^ p_wt) ^
          (N : ℝ)⁻¹ := by
      rw [← Real.rpow_mul (by positivity),
        Real.mul_rpow (by positivity) (Real.exp_pos _).le,
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), ← div_eq_mul_inv,
        ← Real.exp_mul]
      congr 2
      field_simp [hNR_pos.ne']
    have ht3 : (∏ i : Fin s, (φ (TensorQ.toQ (B i))) ^ (θ_c i)) =
        (∏ i : Fin s, (φ (TensorQ.toQ (B i))) ^ (c i)) ^ (N : ℝ)⁻¹ := by
      have hprpow : ∀ w : Finset (Fin s),
          (∏ i ∈ w, (φ (TensorQ.toQ (B i))) ^ (c i)) ^ (N : ℝ)⁻¹ =
            ∏ i ∈ w, ((φ (TensorQ.toQ (B i))) ^ (c i)) ^ (N : ℝ)⁻¹ := by
        intro w
        classical
        induction w using Finset.induction_on with
        | empty => simp
        | insert a w ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha,
            Real.mul_rpow (pow_nonneg (hφB_pos a).le _)
              (Finset.prod_nonneg fun i _ => pow_nonneg (hφB_pos i).le _), ih]
      rw [hprpow Finset.univ]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hφB_pos i).le, ← div_eq_mul_inv]
    rw [ht1, ← mul_assoc, mul_assoc (((k - 1 : ℕ) : ℝ)⁻¹ ^ (N : ℝ)⁻¹), ht2, ht3]
  have hex_pos : ∃ i₀ : Fin s, 0 < θ i₀ := by
    by_contra hall
    push Not at hall
    have h0 : ∑ i : Fin s, θ i = 0 :=
      Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (hθ0 i)
    linarith
  obtain ⟨i₀, hi₀_pos⟩ := hex_pos
  let c_seq : ℕ → Fin s → ℕ := fun N i =>
    if i = i₀ then N - ∑ j ∈ Finset.univ.erase i₀, Nat.floor ((N : ℝ) * θ j)
    else Nat.floor ((N : ℝ) * θ i)
  have hc_sum_seq : ∀ N : ℕ, ∑ i : Fin s, c_seq N i = N := by
    intro N
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hi₀_eq : c_seq N i₀ = N - ∑ j ∈ Finset.univ.erase i₀, Nat.floor ((N : ℝ) * θ j) := by
      simp [c_seq]
    have hrest : ∑ j ∈ Finset.univ.erase i₀, c_seq N j =
        ∑ j ∈ Finset.univ.erase i₀, Nat.floor ((N : ℝ) * θ j) :=
      Finset.sum_congr rfl fun j hj => by simp [c_seq, Finset.ne_of_mem_erase hj]
    rw [hi₀_eq, hrest]
    have hle_N : ∑ j ∈ Finset.univ.erase i₀, Nat.floor ((N : ℝ) * θ j) ≤ N := by
      have hR : ((∑ j ∈ Finset.univ.erase i₀, Nat.floor ((N : ℝ) * θ j) : ℕ) : ℝ) ≤ (N : ℝ) := by
        rw [Nat.cast_sum]
        calc ∑ j ∈ Finset.univ.erase i₀, (Nat.floor ((N : ℝ) * θ j) : ℝ)
            ≤ ∑ j ∈ Finset.univ.erase i₀, ((N : ℝ) * θ j) :=
              Finset.sum_le_sum fun j _ =>
                Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (hθ0 j))
          _ = (N : ℝ) * ∑ j ∈ Finset.univ.erase i₀, θ j := (Finset.mul_sum _ _ _).symm
          _ ≤ (N : ℝ) * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
              have h1 := Finset.add_sum_erase Finset.univ θ (Finset.mem_univ i₀)
              linarith
          _ = (N : ℝ) := mul_one _
      exact_mod_cast hR
    omega
  let θ_seq : ℕ → Fin s → ℝ := fun N i => (c_seq N i : ℝ) / (N : ℝ)
  have hθ_tend : ∀ i : Fin s, Filter.Tendsto (fun N : ℕ => θ_seq N i) Filter.atTop (nhds (θ i)) := by
    have hother : ∀ j ∈ Finset.univ.erase i₀,
        Filter.Tendsto (fun N : ℕ => θ_seq N j) Filter.atTop (nhds (θ j)) := by
      intro j hj
      have hj_ne : j ≠ i₀ := Finset.ne_of_mem_erase hj
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / ε + 1)
      refine ⟨M₀, fun N hN => ?_⟩
      have hNR_pos : (0 : ℝ) < (N : ℝ) := by
        have : (0 : ℝ) < 1 / ε := by positivity
        have : (1 : ℝ) < (M₀ : ℝ) := by linarith
        have : (M₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      dsimp [θ_seq, c_seq]
      rw [if_neg hj_ne, Real.dist_eq, abs_lt]
      have hfl1 : (Nat.floor ((N : ℝ) * θ j) : ℝ) ≤ (N : ℝ) * θ j :=
        Nat.floor_le (mul_nonneg hNR_pos.le (hθ0 j))
      have hfl2 : (N : ℝ) * θ j - 1 < (Nat.floor ((N : ℝ) * θ j) : ℝ) := by
        have := Nat.lt_floor_add_one ((N : ℝ) * θ j); linarith
      have h1N : 1 / (N : ℝ) < ε := by
        have hM_le : (M₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have hmul := mul_lt_mul_of_pos_right (show 1 / ε < (N : ℝ) by linarith) hε
        field_simp at hmul
        rw [div_lt_iff₀ hNR_pos]
        linarith
      constructor
      · have : θ j - 1 / (N : ℝ) < (Nat.floor ((N : ℝ) * θ j) : ℝ) / (N : ℝ) := by
          rw [lt_div_iff₀ hNR_pos, sub_mul, div_mul_cancel₀ _ hNR_pos.ne']
          linarith
        linarith
      · have : (Nat.floor ((N : ℝ) * θ j) : ℝ) / (N : ℝ) ≤ θ j := by
          rw [div_le_iff₀ hNR_pos]
          linarith
        linarith
    intro i
    by_cases hi : i = i₀
    · subst hi
      have hsum_tend : Filter.Tendsto
          (fun N : ℕ => 1 - ∑ j ∈ Finset.univ.erase i, θ_seq N j)
          Filter.atTop (nhds (1 - ∑ j ∈ Finset.univ.erase i, θ j)) :=
        tendsto_const_nhds.sub (tendsto_finsetSum _ hother)
      have hlim_eq : 1 - ∑ j ∈ Finset.univ.erase i, θ j = θ i := by
        have h1 := Finset.add_sum_erase Finset.univ θ (Finset.mem_univ i)
        linarith
      rw [hlim_eq] at hsum_tend
      refine hsum_tend.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
      have hNR_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcN := congrArg (fun x : ℕ => (x : ℝ) / (N : ℝ)) (hc_sum_seq N)
      rw [Nat.cast_sum, Finset.sum_div, div_self hNR_ne,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hcN
      change 1 - ∑ j ∈ Finset.univ.erase i, θ_seq N j = θ_seq N i
      dsimp [θ_seq] at hcN ⊢
      linarith
    · exact hother i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
  have hk1_tend : Filter.Tendsto
      (fun N : ℕ => (((k - 1 : ℕ) : ℝ)) ^ (-(1 / (N : ℝ))))
      Filter.atTop (nhds 1) := by
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    have h0 : Filter.Tendsto (fun N : ℕ => -(1 / (N : ℝ))) Filter.atTop (nhds (-0)) := by
      refine Filter.Tendsto.neg ?_
      simpa [one_div] using tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa [Function.comp_def] using (Real.continuousAt_const_rpow hk1_pos.ne').tendsto.comp h0
  have hpoly_tend : Filter.Tendsto
      (fun N : ℕ => ((((N + 1 : ℕ) : ℝ) ^ s) ^ (-(p_wt / (N : ℝ)))))
      Filter.atTop (nhds 1) := by
    have hexp_tend : Filter.Tendsto
        (fun N : ℕ => Real.exp (- (s : ℝ) * p_wt * (Real.log ((N + 1 : ℕ) : ℝ) / (N : ℝ))))
        Filter.atTop (nhds (Real.exp (- (s : ℝ) * p_wt * 0))) := by
      refine Real.continuous_exp.continuousAt.tendsto.comp
        (Filter.Tendsto.const_mul _ ?_)
      have hsq_tend : Filter.Tendsto (fun N : ℕ => 4 * (Real.sqrt (N : ℝ))⁻¹)
          Filter.atTop (nhds (4 * 0)) := by
        refine Filter.Tendsto.const_mul 4 (tendsto_inv_atTop_zero.comp ?_)
        exact Filter.tendsto_atTop_atTop.mpr fun b =>
          ⟨Nat.ceil (max 0 b ^ 2), fun N hN' => by
            by_cases hb : b ≤ 0
            · exact hb.trans (Real.sqrt_nonneg _)
            · push Not at hb
              have hle : b ^ 2 ≤ (N : ℝ) := by
                calc b ^ 2 = (max 0 b) ^ 2 := by rw [max_eq_right hb.le]
                  _ ≤ (Nat.ceil ((max 0 b) ^ 2) : ℝ) := Nat.le_ceil _
                  _ ≤ (N : ℝ) := by exact_mod_cast hN'
              simpa [Real.sqrt_sq hb.le] using Real.sqrt_le_sqrt hle⟩
      simp only [mul_zero] at hsq_tend
      refine squeeze_zero'
        ((Filter.eventually_ge_atTop 1).mono fun N _ =>
          div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N + 1)))
            (Nat.cast_nonneg N))
        ?_ hsq_tend
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
      have h1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      have hNR_pos : (0 : ℝ) < (N : ℝ) := by linarith
      have hN1_le : ((N + 1 : ℕ) : ℝ) ≤ (2 * (N : ℝ)) := by push_cast; linarith
      have hsq2N : (Real.sqrt (2 * (N : ℝ))) ^ 2 = 2 * (N : ℝ) := Real.sq_sqrt (by positivity)
      have hlog_le : Real.log ((N + 1 : ℕ) : ℝ) ≤ 4 * Real.sqrt (N : ℝ) := by
        calc Real.log ((N + 1 : ℕ) : ℝ)
            ≤ Real.log (2 * (N : ℝ)) := Real.log_le_log (by positivity) hN1_le
          _ = Real.log ((Real.sqrt (2 * (N : ℝ))) ^ 2) := by rw [hsq2N]
          _ = 2 * Real.log (Real.sqrt (2 * (N : ℝ))) := by rw [Real.log_pow]; push_cast; ring
          _ ≤ 2 * (Real.sqrt (2 * (N : ℝ)) - 1) :=
              mul_le_mul_of_nonneg_left
                (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity))) (by positivity)
          _ ≤ 2 * (2 * Real.sqrt (N : ℝ)) := by
              have h2le4 : Real.sqrt (2 * (N : ℝ)) ≤ 2 * Real.sqrt (N : ℝ) := by
                rw [Real.sqrt_mul zero_le_two]
                gcongr
                rw [← Real.sqrt_sq zero_le_two]
                exact Real.sqrt_le_sqrt (by norm_num)
              linarith
          _ = 4 * Real.sqrt (N : ℝ) := by ring
      calc Real.log ((N + 1 : ℕ) : ℝ) / (N : ℝ)
          ≤ (4 * Real.sqrt (N : ℝ)) / (N : ℝ) := div_le_div_of_nonneg_right hlog_le hNR_pos.le
        _ = 4 * (Real.sqrt (N : ℝ))⁻¹ := by
            have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
              Real.mul_self_sqrt hNR_pos.le
            have hsq_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNR_pos).ne'
            field_simp [hNR_pos.ne', hsq_ne]
            linarith
    simp only [mul_zero, Real.exp_zero] at hexp_tend
    refine hexp_tend.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
    have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    rw [Real.rpow_def_of_pos (pow_pos hN1_pos s), Real.log_pow]
    congr 1; ring
  have hH_tend : Filter.Tendsto (fun N : ℕ => ∑ i, Real.negMulLog (θ_seq N i))
      Filter.atTop (nhds (∑ i, Real.negMulLog (θ i))) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    exact Real.continuous_negMulLog.continuousAt.tendsto.comp (hθ_tend i)
  have hprod_tend : Filter.Tendsto
      (fun N : ℕ => ∏ i : Fin s, (φ (TensorQ.toQ (B i))) ^ (θ_seq N i))
      Filter.atTop (nhds (∏ i : Fin s, (φ (TensorQ.toQ (B i))) ^ (θ i))) :=
    tendsto_finsetProd _ fun i _ =>
      (Real.continuousAt_const_rpow (hφB_pos i).ne').tendsto.comp (hθ_tend i)
  have hLHS_tend := ((hk1_tend.mul hpoly_tend).mul
    (Real.continuous_exp.continuousAt.tendsto.comp (Filter.Tendsto.const_mul p_wt hH_tend))).mul
    hprod_tend
  simp only [one_mul] at hLHS_tend
  exact le_of_tendsto hLHS_tend
    ((Filter.eventually_ge_atTop 1).mono fun N hN => hfinite_counts hN (c_seq N) (hc_sum_seq N))

end GTCP35

namespace GTCP4Base

open MME GraphTensorCP

/-! ### 0. Local Edge-Tensor Helpers -/

def edgeLab' {k M : ℕ} (u v : Fin k) (c : Fin M)
    (i j : Fin k) : Fin (edgeDim u v M i j) :=
  if h1 : i = u ∧ j = v then Fin.cast (by simp [edgeDim, h1]) c
  else if h2 : i = v ∧ j = u then Fin.cast (by simp [edgeDim, h2]) c
  else ⟨0, by simp [edgeDim, h1, h2]⟩

private lemma edgeLab'_isSymm {k M : ℕ} (u v : Fin k) (c : Fin M) :
    IsSymmLabel (edgeLab' u v c) := by
  intro i j
  dsimp [edgeLab']
  by_cases h1 : i = u ∧ j = v
  · rcases h1 with ⟨rfl, rfl⟩
    by_cases huv : i = j <;> simp [huv]
  · by_cases h2 : i = v ∧ j = u
    · rcases h2 with ⟨rfl, rfl⟩
      by_cases huv : j = i <;> simp [huv]
    · have h1' : ¬ (j = u ∧ i = v) := fun h => h2 ⟨h.2, h.1⟩
      have h2' : ¬ (j = v ∧ i = u) := fun h => h1 ⟨h.2, h.1⟩
      simp [h1, h2, h1', h2']

noncomputable def eEdge' {K : Type u} [Field K] {k M : ℕ} (u v : Fin k) (c : Fin M)
    (d : Fin k) : (edgeTensor K u v M).V d :=
  Pi.single (edgeLab' u v c d) (1 : K)

lemma edgeTensor_t_eq' {K : Type u} [Field K] {k M : ℕ} (u v : Fin k) (huv : u ≠ v) :
    (edgeTensor K u v M).t = ∑ c : Fin M, tprod K (eEdge' (K := K) u v c) := by
  classical
  dsimp only [edgeTensor, wt]
  let emb : Fin M ↪ ((i : Fin k) → (j : Fin k) → Fin (edgeDim u v M i j)) :=
    ⟨edgeLab' u v, fun c₁ c₂ h => by
      have hval := congrArg Fin.val (congrFun (congrFun h u) v)
      dsimp [edgeLab'] at hval
      rw [dif_pos ⟨rfl, rfl⟩, dif_pos ⟨rfl, rfl⟩] at hval
      exact Fin.ext hval⟩
  have hfilt : Finset.univ.filter
      (fun lab : (i : Fin k) → (j : Fin k) → Fin (edgeDim u v M i j) => IsSymmLabel lab) =
      Finset.univ.map emb := by
    ext lab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hsymm
      let c : Fin M := Fin.cast (by simp [edgeDim, huv]) (lab u v)
      refine ⟨c, ?_⟩
      funext i j; ext
      by_cases h1 : i = u ∧ j = v
      · have hlhs : (emb c i j).1 = c.1 := by
          change (edgeLab' u v c i j).1 = c.1; dsimp only [edgeLab']; rw [dif_pos h1]; rfl
        have hrhs : (lab i j).1 = (lab u v).1 := by cases h1.1; cases h1.2; rfl
        rw [hlhs, hrhs]; rfl
      · by_cases h2 : i = v ∧ j = u
        · have hlhs : (emb c i j).1 = c.1 := by
            change (edgeLab' u v c i j).1 = c.1; dsimp only [edgeLab']; rw [dif_neg h1, dif_pos h2]; rfl
          have hrhs : (lab i j).1 = (lab v u).1 := by cases h2.1; cases h2.2; rfl
          rw [hlhs, hrhs, ← hsymm u v]; rfl
        · have hdim : edgeDim u v M i j = 1 := by simp [edgeDim, h1, h2]
          have hA := (emb c i j).2
          have hB := (lab i j).2
          omega
    · rintro ⟨c, rfl⟩
      exact edgeLab'_isSymm u v c
  rw [hfilt, Finset.sum_map]
  rfl

lemma interchange_tprod' {K : Type u} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V W : ι → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (v : ∀ i, V i) (w : ∀ i, W i) :
    interchange (tprod K v) (tprod K w) = tprod K (fun i => v i ⊗ₜ[K] w i) := by
  show (interchange (tprod K v)) (tprod K w) = _
  unfold interchange
  rw [PiTensorProduct.lift.tprod]
  show (PiTensorProduct.lift (interchangeInner v)) (tprod K w) = _
  rw [PiTensorProduct.lift.tprod]
  rfl

/-! ### 1. Permuted Spectral Points and `sum_perm_specWeight` -/

noncomputable def permuteSpectralPoint {K : Type u} [Field K] {n : ℕ} {hn : 1 < n}
    (φ : Spec K n hn) (π : Equiv.Perm (Fin n)) : Spec K n hn where
  toRingHom := φ.toRingHom.comp (TensorQ.permAut π)
  monotone' := fun h => φ.monotone' (TensorQ.permAut_le π h)

@[simp]
lemma permuteSpectralPoint_toQ {K : Type u} [Field K] {n : ℕ} {hn : 1 < n}
    (φ : Spec K n hn) (π : Equiv.Perm (Fin n)) (X : TensorObj K n) :
    permuteSpectralPoint φ π (TensorQ.toQ X) = φ (TensorQ.toQ (TensorObj.permObj π X)) := by
  dsimp [permuteSpectralPoint]
  exact congrArg φ (TensorQ.permAut_toQ π X)

lemma permObj_comp_iso {K : Type u} [Field K] {n : ℕ}
    (π τ : Equiv.Perm (Fin n)) (X : TensorObj K n) :
    TensorObj.Isomorphic (TensorObj.permObj π (TensorObj.permObj τ X))
      (TensorObj.permObj (π * τ) X) := by
  have heq : ∀ d : Fin n, (TensorObj.permObj π (TensorObj.permObj τ X)).V d =
      (TensorObj.permObj (π * τ) X).V d := fun d => by
    dsimp [TensorObj.permObj]
    rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply]
  let fwd : ∀ d, (TensorObj.permObj π (TensorObj.permObj τ X)).V d →ₗ[K]
      (TensorObj.permObj (π * τ) X).V d := fun d =>
    { toFun := fun x => (heq d) ▸ x
      map_add' := fun x y => by cases heq d; rfl
      map_smul' := fun c x => by cases heq d; rfl }
  let bwd : ∀ d, (TensorObj.permObj (π * τ) X).V d →ₗ[K]
      (TensorObj.permObj π (TensorObj.permObj τ X)).V d := fun d =>
    { toFun := fun x => (heq d).symm ▸ x
      map_add' := fun x y => by cases heq d; rfl
      map_smul' := fun c x => by cases heq d; rfl }
  have hcheck : ∀ {t : PiTensorProduct K X.V},
      PiTensorProduct.map bwd (PiTensorProduct.reindex K X.V (π * τ) t) =
        PiTensorProduct.reindex K (fun i => X.V (τ.symm i)) π
          (PiTensorProduct.reindex K X.V τ t) := by
    intro t
    induction t using PiTensorProduct.induction_on with
    | smul_tprod c v =>
      simp only [map_smul, PiTensorProduct.reindex_tprod, PiTensorProduct.map_tprod]
      congr 2
    | add x y ihx ihy => simp only [map_add, ihx, ihy]
  refine ⟨⟨bwd, hcheck⟩, ⟨fwd, ?_⟩⟩
  change PiTensorProduct.map fwd (PiTensorProduct.reindex K (fun i => X.V (τ.symm i)) π
      (PiTensorProduct.reindex K X.V τ X.t)) = PiTensorProduct.reindex K X.V (π * τ) X.t
  rw [← hcheck (t := X.t), ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
  have hid : (fun d => (fwd d).comp (bwd d)) =
      fun d => (LinearMap.id : (TensorObj.permObj (π * τ) X).V d →ₗ[K] _) := by
    funext d; ext x; dsimp [fwd, bwd]; cases heq d; rfl
  rw [hid, PiTensorProduct.map_id, LinearMap.id_apply]

lemma edgeTensor_permObj_iso {K : Type u} [Field K] {n : ℕ}
    (π : Equiv.Perm (Fin n)) (u v : Fin n) (huv : u ≠ v) (q : ℕ) :
    TensorObj.Isomorphic (TensorObj.permObj π (edgeTensor K u v q))
      (edgeTensor K (π u) (π v) q) := by
  have hpuv : π u ≠ π v := π.injective.ne huv
  have hdim : ∀ d : Fin n,
      (fun j : Fin n => edgeDim u v q (π.symm d) (π.symm j)) =
      (fun j : Fin n => edgeDim (π u) (π v) q d j) := fun d => by
    funext j; dsimp only [edgeDim]
    have hiff : (π.symm d = u ∧ π.symm j = v) ∨ (π.symm d = v ∧ π.symm j = u) ↔
        (d = π u ∧ j = π v) ∨ (d = π v ∧ j = π u) := by
      simp [Equiv.symm_apply_eq]
    rw [if_congr hiff rfl rfl]
  let eqJ : ∀ d : Fin n,
      ((j : Fin n) → Fin (edgeDim (π u) (π v) q d j)) ≃
        ((j : Fin n) → Fin (edgeDim u v q (π.symm d) j)) := fun d =>
    { toFun := fun p j => Fin.cast (by
        have := congrFun (hdim d) (π j)
        simpa using this.symm) (p (π j))
      invFun := fun r j => Fin.cast (by
        have := congrFun (hdim d) j
        exact this) (r (π.symm j))
      left_inv := fun p => by
        funext j; ext; simp only [Fin.val_cast]
        exact congrArg (fun x => (p x).1) (π.apply_symm_apply j)
      right_inv := fun r => by
        funext j; ext; simp only [Fin.val_cast]
        exact congrArg (fun x => (r x).1) (π.symm_apply_apply j) }
  let fwd : ∀ d : Fin n,
      (TensorObj.permObj π (edgeTensor K u v q)).V d →ₗ[K] (edgeTensor K (π u) (π v) q).V d :=
    fun d =>
      { toFun := fun g y => g (eqJ d y)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  let bwd : ∀ d : Fin n,
      (edgeTensor K (π u) (π v) q).V d →ₗ[K] (TensorObj.permObj π (edgeTensor K u v q)).V d :=
    fun d =>
      { toFun := fun g x => g ((eqJ d).symm x)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have heq_lab : ∀ (c : Fin q) (d : Fin n),
      (eqJ d).symm (edgeLab' u v c (π.symm d)) =
        edgeLab' (π u) (π v) c d := fun c d => by
    funext j; ext
    dsimp [eqJ, edgeLab']
    by_cases h1 : π.symm d = u ∧ π.symm j = v
    · have h1' : d = π u ∧ j = π v := ⟨(Equiv.symm_apply_eq π).mp h1.1, (Equiv.symm_apply_eq π).mp h1.2⟩
      rw [dif_pos h1, dif_pos h1']; rfl
    · have h1' : ¬ (d = π u ∧ j = π v) := fun h => h1 ⟨(Equiv.symm_apply_eq π).mpr h.1, (Equiv.symm_apply_eq π).mpr h.2⟩
      by_cases h2 : π.symm d = v ∧ π.symm j = u
      · have h2' : d = π v ∧ j = π u := ⟨(Equiv.symm_apply_eq π).mp h2.1, (Equiv.symm_apply_eq π).mp h2.2⟩
        rw [dif_neg h1, dif_pos h2, dif_neg h1', dif_pos h2']; rfl
      · have h2' : ¬ (d = π v ∧ j = π u) := fun h => h2 ⟨(Equiv.symm_apply_eq π).mpr h.1, (Equiv.symm_apply_eq π).mpr h.2⟩
        rw [dif_neg h1, dif_neg h2, dif_neg h1', dif_neg h2']
  have hbwd_t : PiTensorProduct.map bwd (edgeTensor K (π u) (π v) q).t =
      (TensorObj.permObj π (edgeTensor K u v q)).t := by
    change PiTensorProduct.map bwd (edgeTensor K (π u) (π v) q).t =
      PiTensorProduct.reindex K (edgeTensor K u v q).V π (edgeTensor K u v q).t
    rw [edgeTensor_t_eq' (π u) (π v) hpuv, edgeTensor_t_eq' u v huv,
      map_sum, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [PiTensorProduct.map_tprod, PiTensorProduct.reindex_tprod]
    congr 1; funext d; funext x
    change (Pi.single (edgeLab' (π u) (π v) c d) (1 : K) :
        ((j : Fin n) → Fin (edgeDim (π u) (π v) q d j)) → K) ((eqJ d).symm x) =
      (Pi.single (edgeLab' u v c (π.symm d)) (1 : K) :
        ((j : Fin n) → Fin (edgeDim u v q (π.symm d) j)) → K) x
    rw [← heq_lab c d, Pi.single_apply, Pi.single_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ((eqJ d).symm.injective h1) h2
    · exact absurd (congrArg (eqJ d).symm h2) h1
    · rfl
  refine ⟨⟨bwd, hbwd_t⟩, ⟨fwd, ?_⟩⟩
  rw [← hbwd_t, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
  have hid : (fun d => (fwd d).comp (bwd d)) =
      fun d => (LinearMap.id : (edgeTensor K (π u) (π v) q).V d →ₗ[K] _) := by
    funext d; ext g; funext y; change g ((eqJ d).symm (eqJ d y)) = g y; simp
  rw [hid, PiTensorProduct.map_id, LinearMap.id_apply]

lemma specWeight_permuteSpectralPoint {K : Type u} [Field K] {n : ℕ} {hn : 1 < n}
    (φ : Spec K n hn) (π : Equiv.Perm (Fin n)) (u v : Fin n) :
    specWeight (permuteSpectralPoint φ π) u v = specWeight φ (π u) (π v) := by
  dsimp only [specWeight]
  by_cases huv : u = v
  · subst huv; simp
  · have hpuv : π u ≠ π v := π.injective.ne huv
    rw [if_neg huv, if_neg hpuv, permuteSpectralPoint_toQ]
    congr 1
    exact congrArg φ (Quotient.sound (edgeTensor_permObj_iso π u v huv 2))

lemma specWeight_symm {K : Type u} [Field K] {n : ℕ} {hn : 1 < n}
    (φ : Spec K n hn) (u v : Fin n) :
    specWeight φ u v = specWeight φ v u := by
  dsimp only [specWeight]
  by_cases huv : u = v
  · subst huv; simp
  · rw [if_neg huv, if_neg (Ne.symm huv)]
    have hed : edgeDim u v 2 = edgeDim v u 2 := by
      funext a b; simp only [edgeDim, or_comm]
    congr 2
    rw [edgeTensor, edgeTensor, hed]

lemma sum_perm_specWeight {K : Type u} [Field K] {n : ℕ} (hn : 1 < n) (hn3 : 3 ≤ n)
    (φ : Spec K n hn) {u v : Fin n} (huv : u ≠ v) :
    ∑ π : Equiv.Perm (Fin n), specWeight (permuteSpectralPoint φ π) u v =
      (n.factorial : ℝ) * tPhi φ := by
  simp_rw [specWeight_permuteSpectralPoint]
  let S : Fin n → Fin n → ℝ := fun a b => ∑ π : Equiv.Perm (Fin n), specWeight φ (π a) (π b)
  have hS_const : ∀ {a b : Fin n}, a ≠ b → S a b = S u v := by
    intro a b hab
    let τ₁ := Equiv.swap a u
    have hb₁_ne : τ₁ b ≠ u := fun h => hab (τ₁.injective ((Equiv.swap_apply_left a u).trans h.symm))
    let τ₂ := Equiv.swap (τ₁ b) v
    let τ : Equiv.Perm (Fin n) := τ₂ * τ₁
    have hτa : τ a = u := by
      dsimp [τ, τ₁, τ₂]; rw [Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne hb₁_ne.symm huv
    have hτb : τ b = v := by
      dsimp [τ, τ₂]; exact Equiv.swap_apply_left _ _
    dsimp [S]
    exact (Fintype.sum_equiv (Equiv.mulRight τ)
      (fun π => specWeight φ (π u) (π v))
      (fun π => specWeight φ (π a) (π b))
      fun π => by simp [Equiv.Perm.mul_apply, hτa, hτb]).symm
  let distPairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 ≠ p.2
  let upperPairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
  let swapEmb : Fin n × Fin n ↪ Fin n × Fin n := ⟨Prod.swap, Prod.swap_injective⟩
  have hunion : distPairs = upperPairs ∪ upperPairs.map swapEmb := by
    ext ⟨a, b⟩
    simp only [distPairs, upperPairs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_map, swapEmb, Function.Embedding.coeFn_mk, Prod.exists,
      Prod.swap_prod_mk, Prod.mk.injEq]
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · simp [hlt.ne, hlt]
    · simp
    · exact ⟨fun _ => .inr ⟨b, a, hgt, rfl, rfl⟩, fun _ => hgt.ne'⟩
  have hdisj : Disjoint upperPairs (upperPairs.map swapEmb) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    obtain ⟨⟨c, d⟩, hcd, hswap⟩ := Finset.mem_map.mp h2
    dsimp [swapEmb] at hswap
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hswap
    exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp hcd).2
  have hup_card : upperPairs.card = Nat.choose n 2 := by
    have hord_pair : ∀ {a b : Fin n} (hlt : a < b) (hs2 : ({a, b} : Finset (Fin n)).card = 2),
        ((({a, b} : Finset (Fin n)).orderIsoOfFin hs2 0).1 = a) ∧
        ((({a, b} : Finset (Fin n)).orderIsoOfFin hs2 1).1 = b) := by
      intro a b hlt hs2
      set e := ({a, b} : Finset (Fin n)).orderIsoOfFin hs2
      have he0 : (e 0).1 ∈ ({a, b} : Finset (Fin n)) := (e 0).2
      have he1 : (e 1).1 ∈ ({a, b} : Finset (Fin n)) := (e 1).2
      have h01 : (e 0).1 < (e 1).1 := e.strictMono (by decide)
      rcases Finset.mem_insert.mp he0 with h0 | h0 <;>
        rcases Finset.mem_insert.mp he1 with h1 | h1
      · rw [h0, h1] at h01; exact absurd h01 (lt_irrefl _)
      · exact ⟨h0, Finset.mem_singleton.mp h1⟩
      · rw [Finset.mem_singleton.mp h0, h1] at h01; exact absurd h01 (lt_asymm hlt)
      · rw [Finset.mem_singleton.mp h0, Finset.mem_singleton.mp h1] at h01
        exact absurd h01 (lt_irrefl _)
    let pairToSet : {p : Fin n × Fin n // p ∈ upperPairs} ≃
        {s : Finset (Fin n) // s ∈ Finset.powersetCard 2 Finset.univ} :=
      { toFun := fun p => ⟨{p.1.1, p.1.2}, Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, Finset.card_pair (Finset.mem_filter.mp p.2).2.ne⟩⟩
        invFun := fun s =>
          have hs2 : s.1.card = 2 := (Finset.mem_powersetCard.mp s.2).2
          let e := s.1.orderIsoOfFin hs2
          ⟨((e 0).1, (e 1).1), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, e.strictMono (by decide : (0 : Fin 2) < 1)⟩⟩
        left_inv := fun ⟨⟨a, b⟩, hab⟩ => by
          have hlt := (Finset.mem_filter.mp hab).2
          have hs2 : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair hlt.ne
          exact Subtype.ext (Prod.ext (hord_pair hlt hs2).1 (hord_pair hlt hs2).2)
        right_inv := fun ⟨s, hs⟩ => by
          have hs2 : s.card = 2 := (Finset.mem_powersetCard.mp hs).2
          let e := s.orderIsoOfFin hs2
          apply Subtype.ext; dsimp
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact (e 0).2
            · rw [Finset.mem_singleton.mp hx']; exact (e 1).2
          · refine le_trans (le_of_eq hs2) (le_of_eq ?_)
            exact (Finset.card_pair (Subtype.val_injective.ne
              ((s.orderIsoOfFin hs2).strictMono (by decide : (0 : Fin 2) < 1)).ne)).symm }
    have hcard := Fintype.card_congr pairToSet
    rwa [Fintype.card_coe, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin] at hcard
  have hcard_dist : distPairs.card = 2 * Nat.choose n 2 := by
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, hup_card, two_mul]
  have hsum_dist_eq : ∑ p ∈ distPairs, S p.1 p.2 =
      ((2 * Nat.choose n 2 : ℕ) : ℝ) * S u v := by
    have : ∑ p ∈ distPairs, S p.1 p.2 = ∑ _p ∈ distPairs, S u v :=
      Finset.sum_congr rfl fun p hp => hS_const (Finset.mem_filter.mp hp).2
    rw [this, Finset.sum_const, hcard_dist, nsmul_eq_mul]
  have hsum_dist_swap : ∑ p ∈ distPairs, S p.1 p.2 =
      (Nat.factorial n : ℝ) * (2 * ∑ p ∈ upperPairs, specWeight φ p.1 p.2) := by
    dsimp [S]
    rw [Finset.sum_comm]
    have hper_π : ∀ π : Equiv.Perm (Fin n),
        ∑ p ∈ distPairs, specWeight φ (π p.1) (π p.2) =
          2 * ∑ p ∈ upperPairs, specWeight φ p.1 p.2 := by
      intro π
      let permPair : Fin n × Fin n ≃ Fin n × Fin n := Equiv.prodCongr π π
      have hmap_dist : distPairs.map permPair.toEmbedding = distPairs := by
        ext ⟨a, b⟩
        simp only [distPairs, Finset.mem_map, Equiv.toEmbedding_apply, permPair,
          Equiv.prodCongr_apply, Prod.map_apply, Finset.mem_filter, Finset.mem_univ, true_and,
          Prod.exists, Prod.mk.injEq]
        exact ⟨by rintro ⟨x, y, hxy, rfl, rfl⟩; exact π.injective.ne hxy,
          fun hab => ⟨π.symm a, π.symm b, π.symm.injective.ne hab, by simp, by simp⟩⟩
      have h1 : ∑ p ∈ distPairs, specWeight φ (π p.1) (π p.2) =
          ∑ q ∈ distPairs, specWeight φ q.1 q.2 := by
        conv_rhs => rw [← hmap_dist, Finset.sum_map]
        rfl
      rw [h1, hunion, Finset.sum_union hdisj, Finset.sum_map]
      have hsym_sum : ∑ p ∈ upperPairs, specWeight φ (swapEmb p).1 (swapEmb p).2 =
          ∑ p ∈ upperPairs, specWeight φ p.1 p.2 :=
        Finset.sum_congr rfl fun p _ => specWeight_symm φ p.2 p.1
      rw [hsym_sum, two_mul]
    simp_rw [hper_π, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  have hm_pos : (0 : ℝ) < (Nat.choose n 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n)
  have ht_eq : tPhi φ = (1 / (n.choose 2 : ℝ)) * ∑ p ∈ upperPairs, specWeight φ p.1 p.2 := by
    dsimp [tPhi, upperPairs]
    congr 1
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
  have heq := hsum_dist_eq.symm.trans hsum_dist_swap
  rw [ht_eq]
  push_cast at heq
  field_simp [hm_pos.ne']
  linarith

/-! ### 2. Star Inequality and Positivity of `tPhi` -/

noncomputable def kronListV {K : Type u} [Field K] {d : ℕ} :
    ∀ {N : ℕ} (T : Fin N → TensorObj K d) (i : Fin d),
      (∀ r : Fin N, (T r).V i) → (GTCP35.kronList T).V i
  | 0, _, _, _ => (1 : K)
  | 1, _, _, v => v 0
  | _ + 2, T, i, v => v 0 ⊗ₜ[K] kronListV (fun r => T r.succ) i (fun r => v r.succ)

lemma kronListT_tprod {K : Type u} [Field K] {d : ℕ} :
    ∀ {N : ℕ} (T : Fin N → TensorObj K d) (v : ∀ r : Fin N, ∀ i : Fin d, (T r).V i),
      GTCP35.kronListT T (fun r => tprod K (v r)) =
        tprod K (fun i => kronListV T i (fun r => v r i))
  | 0, _, _ => rfl
  | 1, _, _ => rfl
  | _ + 2, T, v => by
    dsimp only [GTCP35.kronListT, kronListV]
    rw [kronListT_tprod (fun r => T r.succ) (fun r => v r.succ)]
    exact interchange_tprod' (v 0) (fun i => kronListV (fun r => T r.succ) i (fun r => v r.succ i))

noncomputable def kronProdEval {K : Type u} [Field K] {d : ℕ} :
    ∀ {N : ℕ} (T : Fin N → TensorObj K d) (i : Fin d)
      (_ψ : ∀ r : Fin N, (T r).V i →ₗ[K] K),
      (GTCP35.kronList T).V i →ₗ[K] K
  | 0, _, _, _ => LinearMap.id
  | 1, _, _, ψ => ψ 0
  | _ + 2, T, i, ψ =>
    TensorProduct.lift
      { toFun := fun v₀ => (ψ 0 v₀) • kronProdEval (fun r => T r.succ) i (fun r => ψ r.succ)
        map_add' := fun x y => by simp [add_smul]
        map_smul' := fun c x => by simp [smul_smul] }

lemma kronProdEval_kronListV {K : Type u} [Field K] {d : ℕ} :
    ∀ {N : ℕ} (T : Fin N → TensorObj K d) (i : Fin d)
      (ψ : ∀ r : Fin N, (T r).V i →ₗ[K] K)
      (v : ∀ r : Fin N, (T r).V i),
      kronProdEval T i ψ (kronListV T i v) = ∏ r : Fin N, ψ r (v r)
  | 0, _, _, _, _ => by dsimp only [kronProdEval, kronListV]; erw [LinearMap.id_coe]; simp; exact rfl
  | 1, _, _, ψ, v => by dsimp only [kronProdEval, kronListV]; rw [Fin.prod_univ_one]; exact rfl
  | _ + 2, T, i, ψ, v => by
    dsimp only [kronProdEval, kronListV]
    erw [TensorProduct.lift.tmul]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul]
    rw [kronProdEval_kronListV (fun r => T r.succ) i (fun r => ψ r.succ) (fun r => v r.succ)]
    exact (Fin.prod_univ_succ (fun r => ψ r (v r))).symm

lemma spec_apply_ge_one_of_t_ne_zero {K : Type u} [Field K] {k : ℕ} (hk : 1 < k)
    (φ : Spec K k hk) (X : TensorObj K k) (hX : X.t ≠ 0) :
    1 ≤ φ (TensorQ.toQ X) := by
  have hne : TensorQ.toQ X ≠ (0 : TensorQ K k) := by
    intro h0
    have hle : TensorQ.le (TensorQ.toQ X) (TensorQ.toQ (TensorObj.zeroObj : TensorObj K k)) := by
      change TensorQ.le (TensorQ.toQ X) 0
      rw [h0]
      exact (TensorQ.tensorStrassen K k hk).le_refl 0
    have hrest : TensorObj.Restrict X TensorObj.zeroObj :=
      (TensorQ.le_toQ X TensorObj.zeroObj).mp hle
    obtain ⟨f, hf⟩ := hrest
    apply hX
    rw [← hf]
    have hzt : (TensorObj.zeroObj : TensorObj K k).t = 0 := rfl
    rw [hzt, map_zero]
  have harch := (TensorQ.tensorStrassen K k hk).lower_archimedean (TensorQ.toQ X)
  have h1 : TensorQ.le (1 : TensorQ K k) (TensorQ.toQ X) := by
    rcases harch with h0 | h1
    · exact absurd h0 hne
    · exact h1
  have hm := φ.monotone' h1
  change φ (1 : TensorQ K k) ≤ φ (TensorQ.toQ X) at hm
  rwa [map_one] at hm

private lemma edgeTensor_le_diagObj {K : Type u} [Field K] {k M : ℕ}
    (u v : Fin k) (huv : u ≠ v) :
    TensorObj.Restrict (edgeTensor K u v M) (TensorObj.diagObj K k M) := by
  let f : ∀ d : Fin k, (TensorObj.diagObj K k M).V d →ₗ[K] (edgeTensor K u v M).V d := fun d =>
    { toFun := fun vD => ∑ c : Fin M, vD c • eEdge' u v c d
      map_add' := fun x y => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        change (x c + y c) • eEdge' u v c d = _
        rw [add_smul]
      map_smul' := fun α x => by
        change (∑ c : Fin M, (α * x c) • eEdge' u v c d) = α • ∑ c : Fin M, x c • eEdge' u v c d
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [smul_smul] }
  refine ⟨f, ?_⟩
  have htDiag : (TensorObj.diagObj K k M).t =
      ∑ c : Fin M, tprod K (s := (TensorObj.diagObj K k M).V) (fun _ => Pi.single c (1 : K)) := rfl
  change PiTensorProduct.map f (TensorObj.diagObj K k M).t = (edgeTensor K u v M).t
  rw [htDiag, edgeTensor_t_eq' u v huv, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  erw [PiTensorProduct.map_tprod]
  congr 1; funext d
  dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single c]
  · rw [Pi.single_eq_same, one_smul]
  · intro c' _ hc'; rw [Pi.single_eq_of_ne hc', zero_smul]
  · intro hc; exact absurd (Finset.mem_univ c) hc

private lemma edgeTensor_one_equiv {K : Type u} [Field K] {k : ℕ}
    (u v : Fin k) (huv : u ≠ v) :
    TensorQ.toQ (edgeTensor K u v 1) = (1 : TensorQ K k) := by
  apply Quotient.sound
  constructor
  · let f₁ : ∀ d : Fin k, TensorObj.oneObj.V d →ₗ[K] (edgeTensor K u v 1).V d := fun d =>
      { toFun := fun (α : K) => α • eEdge' u v 0 d
        map_add' := fun (x y : K) => add_smul x y _
        map_smul' := fun (c x : K) => by
          change (c * x) • eEdge' u v 0 d = c • (x • eEdge' u v 0 d)
          rw [smul_smul] }
    refine ⟨f₁, ?_⟩
    have htOne : (TensorObj.oneObj : TensorObj K k).t =
        tprod K (s := TensorObj.oneObj.V) (fun _ => (1 : K)) := rfl
    change PiTensorProduct.map f₁ (TensorObj.oneObj : TensorObj K k).t = (edgeTensor K u v 1).t
    rw [htOne, edgeTensor_t_eq' u v huv, Fin.sum_univ_one]
    erw [PiTensorProduct.map_tprod]
    congr 1; funext d
    change (1 : K) • eEdge' (K := K) (M := 1) u v (0 : Fin 1) d =
      eEdge' (K := K) (M := 1) u v (0 : Fin 1) d
    rw [one_smul]
  · let f₂ : ∀ d : Fin k, (edgeTensor K u v 1).V d →ₗ[K] TensorObj.oneObj.V d := fun d =>
      { toFun := fun x => (x (edgeLab' u v 0 d) : K)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine ⟨f₂, ?_⟩
    change PiTensorProduct.map f₂ (edgeTensor K u v 1).t = tprod K (fun _ => (1 : K))
    rw [edgeTensor_t_eq' u v huv, Fin.sum_univ_one, PiTensorProduct.map_tprod]
    congr 1; funext d
    change (Pi.single (edgeLab' u v 0 d) (1 : K) :
        ((j : Fin k) → Fin (edgeDim u v 1 d j)) → K) (edgeLab' u v 0 d) = 1
    rw [Pi.single_eq_same]

private def edgeCoordEquivJ {k a b : ℕ} (u v d j : Fin k) :
    (Fin (edgeDim u v a d j) × Fin (edgeDim u v b d j)) ≃ Fin (edgeDim u v (a * b) d j) :=
  if h : (d = u ∧ j = v) ∨ (d = v ∧ j = u) then
    have ha : edgeDim u v a d j = a := by dsimp [edgeDim]; rw [if_pos h]
    have hb : edgeDim u v b d j = b := by dsimp [edgeDim]; rw [if_pos h]
    have hab : edgeDim u v (a * b) d j = a * b := by dsimp [edgeDim]; rw [if_pos h]
    (Equiv.prodCongr (finCongr ha) (finCongr hb)).trans
      ((finProdFinEquiv (m := a) (n := b)).trans (finCongr hab).symm)
  else
    have ha : edgeDim u v a d j = 1 := by dsimp [edgeDim]; rw [if_neg h]
    have hb : edgeDim u v b d j = 1 := by dsimp [edgeDim]; rw [if_neg h]
    have hab : edgeDim u v (a * b) d j = 1 := by dsimp [edgeDim]; rw [if_neg h]
    { toFun := fun _ => Fin.cast hab.symm 0
      invFun := fun _ => (Fin.cast ha.symm 0, Fin.cast hb.symm 0)
      left_inv := fun ⟨x, y⟩ => by
        have hx := x.2; have hy := y.2
        ext <;> simp <;> omega
      right_inv := fun z => by
        have hz := z.2
        ext; simp; omega }

private def edgeCoordEquiv {k a b : ℕ} (u v d : Fin k) :
    (((j : Fin k) → Fin (edgeDim u v a d j)) × ((j : Fin k) → Fin (edgeDim u v b d j))) ≃
      ((j : Fin k) → Fin (edgeDim u v (a * b) d j)) where
  toFun p j := edgeCoordEquivJ u v d j (p.1 j, p.2 j)
  invFun q :=
    (fun j => ((edgeCoordEquivJ u v d j).symm (q j)).1,
     fun j => ((edgeCoordEquivJ u v d j).symm (q j)).2)
  left_inv p := by ext j <;> simp
  right_inv q := by funext j; simp

private lemma edgeCoordEquiv_edgeLab {k a b : ℕ} (u v d : Fin k)
    (c₁ : Fin a) (c₂ : Fin b) :
    edgeCoordEquiv u v d (edgeLab' u v c₁ d, edgeLab' u v c₂ d) =
      edgeLab' u v (finProdFinEquiv (c₁, c₂)) d := by
  funext j; ext
  change (edgeCoordEquivJ u v d j (edgeLab' u v c₁ d j, edgeLab' u v c₂ d j)).1 =
    (edgeLab' u v (finProdFinEquiv (c₁, c₂)) d j).1
  dsimp only [edgeCoordEquivJ]
  split_ifs with h
  · have hval : ∀ {m : ℕ} (c : Fin m), (edgeLab' u v c d j).1 = c.1 := fun {m} c => by
      dsimp only [edgeLab']
      rcases h with h1 | h2
      · rw [dif_pos h1]; rfl
      · by_cases h1 : d = u ∧ j = v
        · rw [dif_pos h1]; rfl
        · rw [dif_neg h1, dif_pos h2]; rfl
    have hlhs :
        (((Equiv.prodCongr (finCongr (by dsimp [edgeDim]; rw [if_pos h] : edgeDim u v a d j = a))
            (finCongr (by dsimp [edgeDim]; rw [if_pos h] : edgeDim u v b d j = b))).trans
          ((finProdFinEquiv (m := a) (n := b)).trans
            (finCongr (by dsimp [edgeDim]; rw [if_pos h] : edgeDim u v (a * b) d j = a * b)).symm))
          (edgeLab' u v c₁ d j, edgeLab' u v c₂ d j)).1 =
        (finProdFinEquiv (c₁, c₂)).1 := by
      simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, finCongr_symm,
        finCongr_apply, Fin.val_cast]
      refine congrArg (fun p => (finProdFinEquiv (m := a) (n := b) p).1) ?_
      ext <;> simp [hval]
    rw [hlhs, hval]
  · have hdim : edgeDim u v (a * b) d j = 1 := by dsimp [edgeDim]; rw [if_neg h]
    have hR := (edgeLab' u v (finProdFinEquiv (c₁, c₂)) d j).2
    simp only [Equiv.coe_fn_mk, Fin.val_cast, Fin.val_zero]
    omega

private noncomputable def edgeBasisVec {K : Type u} [Field K] {k M : ℕ}
    (u v d : Fin k) (x : (j : Fin k) → Fin (edgeDim u v M d j)) :
    (edgeTensor K u v M).V d :=
  Pi.single x (1 : K)

private lemma edgeTensor_mul_equiv {K : Type u} [Field K] {k a b : ℕ}
    (u v : Fin k) (huv : u ≠ v) :
    TensorQ.toQ (edgeTensor K u v (a * b)) =
      TensorQ.toQ (edgeTensor K u v a) * TensorQ.toQ (edgeTensor K u v b) := by
  rw [← TensorQ.toQ_kron]
  apply Quotient.sound
  have heEdge_apply : ∀ {M : ℕ} (c : Fin M) (d : Fin k)
      (x : (j : Fin k) → Fin (edgeDim u v M d j)),
      eEdge' (K := K) u v c d x = if x = edgeLab' u v c d then 1 else 0 := fun {M} c d x => by
    change (Pi.single (edgeLab' u v c d) (1 : K) :
        ((j : Fin k) → Fin (edgeDim u v M d j)) → K) x = _
    rw [Pi.single_apply]
  have hsum_inter :
      interchange (∑ c₁ : Fin a, tprod K (eEdge' (K := K) u v c₁))
          (∑ c₂ : Fin b, tprod K (eEdge' (K := K) u v c₂)) =
        ∑ p : Fin a × Fin b,
          interchange (tprod K (eEdge' (K := K) u v p.1)) (tprod K (eEdge' (K := K) u v p.2)) := by
    conv_lhs => arg 1; rw [map_sum]
    rw [LinearMap.sum_apply]
    simp_rw [map_sum]
    exact (Fintype.sum_prod_type' _).symm
  constructor
  · let f : ∀ d : Fin k,
        ((edgeTensor K u v a).V d ⊗[K] (edgeTensor K u v b).V d) →ₗ[K]
          (edgeTensor K u v (a * b)).V d := fun d =>
      TensorProduct.lift
        { toFun := fun (g₁ : ((j : Fin k) → Fin (edgeDim u v a d j)) → K) =>
            { toFun := fun (g₂ : ((j : Fin k) → Fin (edgeDim u v b d j)) → K) y =>
                let p := (edgeCoordEquiv u v d).symm y
                g₁ p.1 * g₂ p.2
              map_add' := fun x y => by funext z; dsimp only; exact mul_add _ _ _
              map_smul' := fun c x => by funext z; dsimp only; exact (mul_left_comm c _ _).symm }
          map_add' := fun x y => by
            apply LinearMap.ext; intro g₂; funext z; dsimp only; exact add_mul _ _ _
          map_smul' := fun c x => by
            apply LinearMap.ext; intro g₂; funext z; dsimp only; exact mul_assoc _ _ _ }
    refine ⟨f, ?_⟩
    have hf_tmul : ∀ (d : Fin k) (c₁ : Fin a) (c₂ : Fin b),
        f d (eEdge' u v c₁ d ⊗ₜ[K] eEdge' u v c₂ d) =
          eEdge' u v (finProdFinEquiv (c₁, c₂)) d := fun d c₁ c₂ => by
      funext y
      change (eEdge' (K := K) u v c₁ d ((edgeCoordEquiv u v d).symm y).1) *
          (eEdge' (K := K) u v c₂ d ((edgeCoordEquiv u v d).symm y).2) =
        eEdge' (K := K) u v (finProdFinEquiv (c₁, c₂)) d y
      rw [heEdge_apply, heEdge_apply, heEdge_apply, ← edgeCoordEquiv_edgeLab u v d c₁ c₂]
      by_cases hy : y = edgeCoordEquiv u v d (edgeLab' u v c₁ d, edgeLab' u v c₂ d)
      · subst hy; rw [Equiv.symm_apply_apply]; simp
      · have hne : (edgeCoordEquiv u v d).symm y ≠ (edgeLab' u v c₁ d, edgeLab' u v c₂ d) :=
          fun h => hy ((Equiv.symm_apply_eq _).mp h)
        rw [if_neg hy]
        by_cases h1 : ((edgeCoordEquiv u v d).symm y).1 = edgeLab' u v c₁ d
        · have h2 : ((edgeCoordEquiv u v d).symm y).2 ≠ edgeLab' u v c₂ d :=
            fun h => hne (Prod.ext h1 h)
          simp [h2]
        · simp [h1]
    change PiTensorProduct.map f (interchange (edgeTensor K u v a).t (edgeTensor K u v b).t) =
      (edgeTensor K u v (a * b)).t
    rw [edgeTensor_t_eq' u v huv, edgeTensor_t_eq' u v huv, edgeTensor_t_eq' u v huv]
    rw [hsum_inter, map_sum]
    refine Fintype.sum_equiv finProdFinEquiv _ _ fun p => ?_
    rw [interchange_tprod', PiTensorProduct.map_tprod]
    congr 1; funext d; exact hf_tmul d p.1 p.2
  · let g : ∀ d : Fin k,
        (edgeTensor K u v (a * b)).V d →ₗ[K]
          ((edgeTensor K u v a).V d ⊗[K] (edgeTensor K u v b).V d) := fun d =>
      { toFun := fun (h : ((j : Fin k) → Fin (edgeDim u v (a * b) d j)) → K) =>
          ∑ y : ((j : Fin k) → Fin (edgeDim u v (a * b) d j)),
            h y • (edgeBasisVec (K := K) u v d ((edgeCoordEquiv u v d).symm y).1 ⊗ₜ[K]
                   edgeBasisVec (K := K) u v d ((edgeCoordEquiv u v d).symm y).2)
        map_add' := fun (x₁ x₂ : ((j : Fin k) → Fin (edgeDim u v (a * b) d j)) → K) => by
          change (∑ y, (x₁ y + x₂ y) • _) = (∑ y, x₁ y • _) + ∑ y, x₂ y • _
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          erw [add_smul]
        map_smul' := fun c (h : ((j : Fin k) → Fin (edgeDim u v (a * b) d j)) → K) => by
          change (∑ y, (c * h y) • _) = c • ∑ y, h y • _
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          erw [smul_smul] }
    refine ⟨g, ?_⟩
    have hg_single : ∀ (d : Fin k) (c₁ : Fin a) (c₂ : Fin b),
        g d (eEdge' u v (finProdFinEquiv (c₁, c₂)) d) =
          eEdge' u v c₁ d ⊗ₜ[K] eEdge' u v c₂ d := fun d c₁ c₂ => by
      change ∑ y : ((j : Fin k) → Fin (edgeDim u v (a * b) d j)),
        eEdge' (K := K) u v (finProdFinEquiv (c₁, c₂)) d y •
          (edgeBasisVec (K := K) u v d ((edgeCoordEquiv u v d).symm y).1 ⊗ₜ[K]
           edgeBasisVec (K := K) u v d ((edgeCoordEquiv u v d).symm y).2) =
        eEdge' u v c₁ d ⊗ₜ[K] eEdge' u v c₂ d
      have hlab := edgeCoordEquiv_edgeLab u v d c₁ c₂
      rw [Finset.sum_eq_single (edgeCoordEquiv u v d (edgeLab' u v c₁ d, edgeLab' u v c₂ d))]
      · rw [heEdge_apply, ← hlab, if_pos rfl, one_smul, Equiv.symm_apply_apply]
        rfl
      · intro y _ hy
        rw [heEdge_apply, ← hlab, if_neg hy, zero_smul]
      · intro hy; exact absurd (Finset.mem_univ _) hy
    change PiTensorProduct.map g (edgeTensor K u v (a * b)).t =
      interchange (edgeTensor K u v a).t (edgeTensor K u v b).t
    rw [edgeTensor_t_eq' u v huv, edgeTensor_t_eq' u v huv, edgeTensor_t_eq' u v huv]
    rw [map_sum, hsum_inter]
    refine (Fintype.sum_equiv finProdFinEquiv _ _ fun p => ?_).symm
    rw [interchange_tprod', PiTensorProduct.map_tprod]
    congr 1; funext d; exact (hg_single d p.1 p.2).symm

private lemma edgeTensor_mono {K : Type u} [Field K] {k a b : ℕ}
    (u v : Fin k) (huv : u ≠ v) (hab : a ≤ b) :
    TensorObj.Restrict (edgeTensor K u v a) (edgeTensor K u v b) := by
  let emb : ∀ d : Fin k,
      ((j : Fin k) → Fin (edgeDim u v a d j)) →
        ((j : Fin k) → Fin (edgeDim u v b d j)) := fun d p j =>
    if h1 : d = u ∧ j = v then ⟨(p j).1, by
      have ha : edgeDim u v a d j = a := by dsimp [edgeDim]; rw [if_pos (.inl h1)]
      have hb : edgeDim u v b d j = b := by dsimp [edgeDim]; rw [if_pos (.inl h1)]
      have hp : (p j).1 < a := Nat.lt_of_lt_of_eq (p j).2 ha
      omega⟩
    else if h2 : d = v ∧ j = u then ⟨(p j).1, by
      have ha : edgeDim u v a d j = a := by dsimp [edgeDim]; rw [if_pos (.inr h2)]
      have hb : edgeDim u v b d j = b := by dsimp [edgeDim]; rw [if_pos (.inr h2)]
      have hp : (p j).1 < a := Nat.lt_of_lt_of_eq (p j).2 ha
      omega⟩
    else ⟨0, by simp [edgeDim, h1, h2]⟩
  have hemb_inj : ∀ d, Function.Injective (emb d) := fun d p₁ p₂ h => by
    funext j; ext
    have hj := congrArg Fin.val (congrFun h j)
    dsimp only [emb] at hj
    by_cases h1 : d = u ∧ j = v
    · rw [dif_pos h1, dif_pos h1] at hj; exact hj
    · by_cases h2 : d = v ∧ j = u
      · rw [dif_neg h1, dif_pos h2, dif_neg h1, dif_pos h2] at hj; exact hj
      · have hdim : edgeDim u v a d j = 1 := by simp [edgeDim, h1, h2]
        have ha1 := (p₁ j).2; have ha2 := (p₂ j).2; omega
  have hemb_lab : ∀ (d : Fin k) (c : Fin a),
      emb d (edgeLab' u v c d) = edgeLab' u v ⟨c.1, lt_of_lt_of_le c.2 hab⟩ d := fun d c => by
    funext j; ext
    dsimp [emb, edgeLab']
    split_ifs <;> rfl
  let f : ∀ d : Fin k, (edgeTensor K u v b).V d →ₗ[K] (edgeTensor K u v a).V d := fun d =>
    { toFun := fun g p => g (emb d p)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨f, ?_⟩
  rw [edgeTensor_t_eq' u v huv, edgeTensor_t_eq' u v huv, map_sum]
  let incl : Fin a ↪ Fin b := ⟨fun c => ⟨c.1, lt_of_lt_of_le c.2 hab⟩,
    fun c₁ c₂ h => Fin.ext (congrArg (Fin.val : Fin b → ℕ) h)⟩
  rw [← Finset.sum_subset (s₁ := Finset.univ.map incl) (Finset.subset_univ _)]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [PiTensorProduct.map_tprod]
    congr 1; funext d; funext p
    change (Pi.single (edgeLab' u v ⟨c.1, lt_of_lt_of_le c.2 hab⟩ d) (1 : K) :
        ((j : Fin k) → Fin (edgeDim u v b d j)) → K) (emb d p) =
      (Pi.single (edgeLab' u v c d) (1 : K) :
        ((j : Fin k) → Fin (edgeDim u v a d j)) → K) p
    rw [← hemb_lab d c, Pi.single_apply, Pi.single_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hemb_inj d h1) h2
    · exact absurd (congrArg (emb d) h2) h1
    · rfl
  · intro c _ hnot
    have hc_not : ∀ c' : Fin a, c'.1 ≠ c.1 := fun c' h => hnot <|
      Finset.mem_map.mpr ⟨c', Finset.mem_univ _, Fin.ext h⟩
    have hkill : f u (eEdge' u v c u) = 0 := by
      funext p
      change (Pi.single (edgeLab' u v c u) (1 : K) :
          ((j : Fin k) → Fin (edgeDim u v b u j)) → K) (emb u p) = 0
      rw [Pi.single_eq_of_ne]
      intro h
      have hv := congrArg Fin.val (congrFun h v)
      dsimp [emb, edgeLab'] at hv
      rw [dif_pos ⟨rfl, rfl⟩, dif_pos ⟨rfl, rfl⟩] at hv
      exact hc_not ⟨(p v).1, by
        have ha : edgeDim u v a u v = a := by dsimp [edgeDim]; rw [if_pos (.inl ⟨rfl, rfl⟩)]
        exact Nat.lt_of_lt_of_eq (p v).2 ha⟩ hv
    rw [PiTensorProduct.map_tprod]
    exact (PiTensorProduct.tprod K).map_coord_zero u hkill

lemma specWeight_bounds {K : Type u} [Field K] {k : ℕ} (hk : 1 < k)
    (φ : Spec K k hk) {u v : Fin k} (huv : u ≠ v) :
    0 ≤ specWeight φ u v ∧ specWeight φ u v ≤ 1 := by
  dsimp only [specWeight]
  rw [if_neg huv]
  have h1 : TensorQ.le (1 : TensorQ K k) (TensorQ.toQ (edgeTensor K u v 2)) := by
    rw [← edgeTensor_one_equiv (K := K) u v huv, TensorQ.le_toQ]
    exact edgeTensor_mono u v huv (by omega)
  have h2 : TensorQ.le (TensorQ.toQ (edgeTensor K u v 2)) (2 : TensorQ K k) := by
    change TensorQ.le (TensorQ.toQ (edgeTensor K u v 2)) ((2 : ℕ) : TensorQ K k)
    rw [TensorQ.natCast_eq, TensorQ.le_toQ]
    exact edgeTensor_le_diagObj u v huv
  have hφ1 : (1 : ℝ) ≤ φ (TensorQ.toQ (edgeTensor K u v 2)) := by
    have hm := φ.monotone' h1
    change φ (1 : TensorQ K k) ≤ φ (TensorQ.toQ (edgeTensor K u v 2)) at hm
    rwa [map_one] at hm
  have hφ2 : φ (TensorQ.toQ (edgeTensor K u v 2)) ≤ 2 := by
    have hm := φ.monotone' h2
    change φ (TensorQ.toQ (edgeTensor K u v 2)) ≤ φ ((2 : ℕ) : TensorQ K k) at hm
    rwa [map_natCast] at hm
  constructor
  · exact Real.logb_nonneg (by norm_num) hφ1
  · rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith)]
    simpa using hφ2

lemma spec_edgeTensor_pow {K : Type u} [Field K] {k : ℕ} (hk : 1 < k)
    (φ : Spec K k hk) {u v : Fin k} (huv : u ≠ v) {q : ℕ} (hq : 0 < q) :
    φ (TensorQ.toQ (edgeTensor K u v q)) = (q : ℝ) ^ specWeight φ u v := by
  set p_wt := specWeight φ u v
  have hp_def : (2 : ℝ) ^ p_wt = φ (TensorQ.toQ (edgeTensor K u v 2)) := by
    dsimp [p_wt, specWeight]
    rw [if_neg huv]
    have h1 : TensorQ.le (1 : TensorQ K k) (TensorQ.toQ (edgeTensor K u v 2)) := by
      rw [← edgeTensor_one_equiv (K := K) u v huv, TensorQ.le_toQ]
      exact edgeTensor_mono u v huv (by omega)
    have hφ1 : (0 : ℝ) < φ (TensorQ.toQ (edgeTensor K u v 2)) := by
      have hm := φ.monotone' h1
      change φ (1 : TensorQ K k) ≤ φ (TensorQ.toQ (edgeTensor K u v 2)) at hm
      rw [map_one] at hm
      linarith
    exact Real.rpow_logb (by norm_num) (by norm_num) hφ1
  have h_pow_edge : ∀ (a r : ℕ),
      TensorQ.toQ (edgeTensor K u v (a ^ r)) = (TensorQ.toQ (edgeTensor K u v a)) ^ r := by
    intro a r
    induction r with
    | zero => simp [edgeTensor_one_equiv u v huv]
    | succ r ih => rw [pow_succ, edgeTensor_mul_equiv u v huv, ih, pow_succ]
  have hp_pow : ∀ n : ℕ, ((2 : ℝ) ^ p_wt) ^ n = ((2 : ℝ) ^ n) ^ p_wt := fun n => by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ p_wt) n, ← Real.rpow_mul (by positivity),
      mul_comm p_wt (n : ℝ), Real.rpow_mul (by positivity), Real.rpow_natCast]
  have hφ_pow_lo : ∀ r : ℕ, 1 ≤ r →
      ((q : ℝ) ^ r / 2) ^ p_wt ≤ (φ (TensorQ.toQ (edgeTensor K u v q))) ^ r := by
    intro r _
    set m := Nat.log 2 (q ^ r)
    have hqr_pos : 0 < q ^ r := Nat.pow_pos hq
    have hm_le : 2 ^ m ≤ q ^ r := Nat.pow_log_le_self 2 hqr_pos.ne'
    have hlt_m : q ^ r < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by omega) (q ^ r)
    have h2m_le : TensorQ.le (TensorQ.toQ (edgeTensor K u v (2 ^ m)))
        (TensorQ.toQ (edgeTensor K u v (q ^ r))) := by
      rw [TensorQ.le_toQ]; exact edgeTensor_mono u v huv hm_le
    have hφm := φ.monotone' h2m_le
    change φ (TensorQ.toQ (edgeTensor K u v (2 ^ m))) ≤ φ (TensorQ.toQ (edgeTensor K u v (q ^ r))) at hφm
    rw [h_pow_edge 2 m, h_pow_edge q r, map_pow, map_pow, ← hp_def, hp_pow] at hφm
    have hp_nn : 0 ≤ p_wt := (specWeight_bounds hk φ huv).1
    have hdiv_le : (q : ℝ) ^ r / 2 ≤ (2 : ℝ) ^ m := by
      have h1 : ((q ^ r : ℕ) : ℝ) ≤ (2 ^ (m + 1) : ℕ) := by exact_mod_cast hlt_m.le
      push_cast at h1
      rw [pow_succ] at h1
      linarith
    exact (Real.rpow_le_rpow (by positivity) hdiv_le hp_nn).trans hφm
  have hφ_pow_hi : ∀ r : ℕ, 1 ≤ r →
      (φ (TensorQ.toQ (edgeTensor K u v q))) ^ r ≤ (2 * (q : ℝ) ^ r) ^ p_wt := by
    intro r _
    set m := Nat.log 2 (q ^ r)
    have hqr_pos : 0 < q ^ r := Nat.pow_pos hq
    have hm_le : 2 ^ m ≤ q ^ r := Nat.pow_log_le_self 2 hqr_pos.ne'
    have hlt_m : q ^ r < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by omega) (q ^ r)
    have h2m_ge : TensorQ.le (TensorQ.toQ (edgeTensor K u v (q ^ r)))
        (TensorQ.toQ (edgeTensor K u v (2 ^ (m + 1)))) := by
      rw [TensorQ.le_toQ]; exact edgeTensor_mono u v huv hlt_m.le
    have hφm := φ.monotone' h2m_ge
    change φ (TensorQ.toQ (edgeTensor K u v (q ^ r))) ≤ φ (TensorQ.toQ (edgeTensor K u v (2 ^ (m + 1)))) at hφm
    rw [h_pow_edge q r, h_pow_edge 2 (m + 1), map_pow, map_pow, ← hp_def, hp_pow] at hφm
    have hp_nn : 0 ≤ p_wt := (specWeight_bounds hk φ huv).1
    have hle_mul : ((2 : ℝ) ^ (m + 1)) ≤ 2 * (q : ℝ) ^ r := by
      have h1 : ((2 ^ m : ℕ) : ℝ) ≤ ((q ^ r : ℕ) : ℝ) := by exact_mod_cast hm_le
      push_cast at h1
      rw [pow_succ]
      linarith
    exact hφm.trans (Real.rpow_le_rpow (by positivity) hle_mul hp_nn)
  have hφ_nn : 0 ≤ φ (TensorQ.toQ (edgeTensor K u v q)) := MME.AsymptoticSpectrumPoint.nonneg φ _
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hp_nn : 0 ≤ p_wt := (specWeight_bounds hk φ huv).1
  have hr_lo : ∀ r : ℕ, 1 ≤ r →
      ((2 : ℝ)⁻¹) ^ (p_wt / (r : ℝ)) * (q : ℝ) ^ p_wt ≤ φ (TensorQ.toQ (edgeTensor K u v q)) := by
    intro r hr
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hrpow := Real.rpow_le_rpow (by positivity) (hφ_pow_lo r hr) (inv_nonneg.mpr hrpos.le)
    rw [← Real.rpow_natCast (φ _), ← Real.rpow_mul hφ_nn, mul_inv_cancel₀ hrpos.ne',
      Real.rpow_one] at hrpow
    have h1 : (((q : ℝ) ^ r / 2) ^ p_wt) ^ (r : ℝ)⁻¹ =
        ((2 : ℝ)⁻¹) ^ (p_wt / (r : ℝ)) * (q : ℝ) ^ p_wt := by
      rw [div_eq_mul_inv ((q : ℝ) ^ r) 2, mul_comm ((q : ℝ) ^ r) (2 : ℝ)⁻¹,
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast (q : ℝ) r, ← Real.rpow_mul hqR_pos.le]
      congr 1; field_simp
    rw [h1] at hrpow
    exact hrpow
  have hr_hi : ∀ r : ℕ, 1 ≤ r →
      φ (TensorQ.toQ (edgeTensor K u v q)) ≤ (2 : ℝ) ^ (p_wt / (r : ℝ)) * (q : ℝ) ^ p_wt := by
    intro r hr
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hrpow := Real.rpow_le_rpow (pow_nonneg hφ_nn r) (hφ_pow_hi r hr) (inv_nonneg.mpr hrpos.le)
    rw [← Real.rpow_natCast (φ _), ← Real.rpow_mul hφ_nn, mul_inv_cancel₀ hrpos.ne',
      Real.rpow_one] at hrpow
    have h1 : ((2 * (q : ℝ) ^ r) ^ p_wt) ^ (r : ℝ)⁻¹ =
        (2 : ℝ) ^ (p_wt / (r : ℝ)) * (q : ℝ) ^ p_wt := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast (q : ℝ) r, ← Real.rpow_mul hqR_pos.le]
      congr 1
      congr 1; field_simp
    rw [h1] at hrpow
    exact hrpow
  have ht_lo : Tendsto (fun r : ℕ => ((2 : ℝ)⁻¹) ^ (p_wt / (r : ℝ)) * (q : ℝ) ^ p_wt)
      atTop (nhds ((q : ℝ) ^ p_wt)) := by
    have h0 : Tendsto (fun r : ℕ => p_wt / (r : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h1 := ((Real.continuousAt_const_rpow (by norm_num : (2 : ℝ)⁻¹ ≠ 0)).tendsto.comp h0).mul
      (tendsto_const_nhds (x := (q : ℝ) ^ p_wt))
    simpa using h1
  have ht_hi : Tendsto (fun r : ℕ => (2 : ℝ) ^ (p_wt / (r : ℝ)) * (q : ℝ) ^ p_wt)
      atTop (nhds ((q : ℝ) ^ p_wt)) := by
    have h0 : Tendsto (fun r : ℕ => p_wt / (r : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h1 := ((Real.continuousAt_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp h0).mul
      (tendsto_const_nhds (x := (q : ℝ) ^ p_wt))
    simpa using h1
  exact le_antisymm
    (ge_of_tendsto ht_hi (eventually_atTop.mpr ⟨1, hr_hi⟩))
    (le_of_tendsto ht_lo (eventually_atTop.mpr ⟨1, hr_lo⟩))

lemma specWeight_star_ge_one {K : Type u} [Field K] {n : ℕ} (hn : 1 < n)
    (φ : Spec K n hn) (i : Fin n) :
    1 ≤ ∑ j ∈ Finset.univ.erase i, specWeight φ i j := by
  classical
  let m := n - 1
  have hm : 1 ≤ m := by omega
  let eOther : Fin m ≃ {j : Fin n // j ≠ i} :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique])).symm
  let other : Fin m → Fin n := fun r => (eOther r).1
  have hother_ne : ∀ r, other r ≠ i := fun r => (eOther r).2
  let T_blk : Fin m → TensorObj K n := fun r => edgeTensor K i (other r) 2
  let T_star : TensorObj K n := GTCP35.kronList T_blk
  have h_le_star : TensorObj.Restrict (TensorObj.diagObj K n 2) T_star := by
    let f : ∀ d : Fin n, T_star.V d →ₗ[K] (TensorObj.diagObj K n 2).V d := fun d =>
      { toFun := fun x c =>
          kronProdEval T_blk d (fun r => LinearMap.proj (edgeLab' i (other r) c d)) x
        map_add' := fun x y => by funext c; exact map_add _ x y
        map_smul' := fun α x => by funext c; exact map_smul _ α x }
    refine ⟨f, ?_⟩
    have hT_t : T_star.t = ∑ f_vec : (Fin m → Fin 2),
        tprod K (fun d => kronListV T_blk d (fun r => eEdge' i (other r) (f_vec r) d)) := by
      dsimp only [T_star]
      rw [GTCP35.kronList_t_eq]
      have hblk_t : (fun r => (T_blk r).t) =
          fun r => ∑ c : Fin 2, tprod K (eEdge' (K := K) i (other r) c) := by
        funext r
        exact edgeTensor_t_eq' i (other r) (hother_ne r).symm
      rw [hblk_t, GTCP35.kronListT_sum]
      refine Finset.sum_congr rfl fun f_vec _ => ?_
      exact kronListT_tprod T_blk (fun r d => eEdge' i (other r) (f_vec r) d)
    have htDiag : (TensorObj.diagObj K n 2).t =
        ∑ c₀ : Fin 2, tprod K (s := (TensorObj.diagObj K n 2).V)
          (fun _ => Pi.single c₀ (1 : K)) := rfl
    rw [hT_t, map_sum, htDiag]
    let constVec : Fin 2 → (Fin m → Fin 2) := fun c₀ _ => c₀
    have hconst_inj : Function.Injective constVec := fun c₁ c₂ h =>
      congrFun h ⟨0, hm⟩
    let embConst : Fin 2 ↪ (Fin m → Fin 2) := ⟨constVec, hconst_inj⟩
    rw [← Finset.sum_subset (s₁ := Finset.univ.map embConst) (Finset.subset_univ _)]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun c₀ _ => ?_
      erw [PiTensorProduct.map_tprod]
      congr 1; funext d; funext c
      change kronProdEval T_blk d (fun r => LinearMap.proj (edgeLab' i (other r) c d))
          (kronListV T_blk d fun r => eEdge' i (other r) c₀ d) = (Pi.single c₀ (1 : K) : Fin 2 → K) c
      erw [kronProdEval_kronListV]
      change (∏ r : Fin m,
        (Pi.single (edgeLab' i (other r) c₀ d) (1 : K) :
            ((j : Fin n) → Fin (edgeDim i (other r) 2 d j)) → K)
          (edgeLab' i (other r) c d)) = (Pi.single c₀ (1 : K) : Fin 2 → K) c
      rw [Pi.single_apply]
      by_cases hc : c = c₀
      · subst hc
        rw [if_pos rfl]
        exact Finset.prod_eq_one fun r _ => Pi.single_eq_same _ _
      · rw [if_neg hc]
        by_cases hdi : d = i
        · subst hdi
          refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, hm⟩) ?_
          rw [Pi.single_eq_of_ne]
          intro heq
          have hv := congrArg Fin.val (congrFun heq (other ⟨0, hm⟩))
          dsimp [edgeLab'] at hv
          rw [dif_pos ⟨rfl, rfl⟩, dif_pos ⟨rfl, rfl⟩] at hv
          exact hc (Fin.ext hv)
        · let r_d : Fin m := eOther.symm ⟨d, hdi⟩
          have hr_d : other r_d = d := congrArg Subtype.val (eOther.apply_symm_apply ⟨d, hdi⟩)
          refine Finset.prod_eq_zero (Finset.mem_univ r_d) ?_
          rw [Pi.single_eq_of_ne]
          intro heq
          have hv := congrArg Fin.val (congrFun heq i)
          dsimp [edgeLab'] at hv
          have hni : ¬ (d = i ∧ i = other r_d) := fun h => hdi h.1
          rw [dif_neg hni, dif_pos ⟨hr_d.symm, rfl⟩, dif_neg hni, dif_pos ⟨hr_d.symm, rfl⟩] at hv
          exact hc (Fin.ext hv)
    · intro f_vec _ hnot
      have hex_ne : ∀ c : Fin 2, ∃ r : Fin m, f_vec r ≠ c := by
        intro c; by_contra hall; push Not at hall
        exact hnot (Finset.mem_map.mpr ⟨c, Finset.mem_univ _, funext fun r => (hall r).symm⟩)
      have hkill : f i (kronListV T_blk i (fun r => eEdge' i (other r) (f_vec r) i)) = 0 := by
        funext c
        change kronProdEval T_blk i (fun r => LinearMap.proj (edgeLab' i (other r) c i))
            (kronListV T_blk i fun r => eEdge' i (other r) (f_vec r) i) = 0
        erw [kronProdEval_kronListV]
        obtain ⟨r, hr⟩ := hex_ne c
        refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
        change (Pi.single (edgeLab' i (other r) (f_vec r) i) (1 : K) :
            ((j : Fin n) → Fin (edgeDim i (other r) 2 i j)) → K)
          (edgeLab' i (other r) c i) = 0
        rw [Pi.single_eq_of_ne]
        intro heq
        have hv := congrArg Fin.val (congrFun heq (other r))
        dsimp [edgeLab'] at hv
        rw [dif_pos ⟨rfl, rfl⟩, dif_pos ⟨rfl, rfl⟩] at hv
        exact hr (Fin.ext hv.symm)
      erw [PiTensorProduct.map_tprod]
      exact (PiTensorProduct.tprod K).map_coord_zero i hkill
  have hleQ : TensorQ.le ((2 : ℕ) : TensorQ K n) (TensorQ.toQ T_star) := by
    rw [TensorQ.natCast_eq, TensorQ.le_toQ]
    exact h_le_star
  have hφ_le := φ.monotone' hleQ
  change φ ((2 : ℕ) : TensorQ K n) ≤ φ (TensorQ.toQ T_star) at hφ_le
  rw [map_natCast, show T_star = GTCP35.kronList T_blk from rfl, GTCP35.toQ_kronList, map_prod] at hφ_le
  have hprod_eq : (∏ r : Fin m, φ (TensorQ.toQ (T_blk r))) =
      (2 : ℝ) ^ (∑ r : Fin m, specWeight φ i (other r)) := by
    have hterm : ∀ r : Fin m, φ (TensorQ.toQ (T_blk r)) = (2 : ℝ) ^ specWeight φ i (other r) :=
      fun r => spec_edgeTensor_pow hn φ (hother_ne r).symm (by norm_num)
    simp_rw [hterm]
    rw [Real.rpow_sum_of_pos zero_lt_two]
  rw [hprod_eq] at hφ_le
  have h2_eq : ((2 : ℕ) : ℝ) = (2 : ℝ) ^ (1 : ℝ) := by norm_num
  rw [h2_eq] at hφ_le
  have hsum_ge : 1 ≤ ∑ r : Fin m, specWeight φ i (other r) := by
    by_contra hlt
    push Not at hlt
    have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlt
    linarith
  have hsum_eq : ∑ r : Fin m, specWeight φ i (other r) =
      ∑ j ∈ Finset.univ.erase i, specWeight φ i j := by
    symm
    refine Finset.sum_bij (fun j hj => eOther.symm ⟨j, Finset.ne_of_mem_erase hj⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun j₁ hj₁ j₂ hj₂ h => by
        have h1 := congrArg (fun r => (eOther r).1) h
        simpa using h1)
      (fun r _ => ⟨other r, Finset.mem_erase.mpr ⟨hother_ne r, Finset.mem_univ _⟩, by simp [other]⟩)
      (fun j hj => by simp [other])
  rwa [hsum_eq] at hsum_ge

lemma tPhi_pos {K : Type u} [Field K] {n : ℕ} (hn : 1 < n) (hn3 : 3 ≤ n)
    (φ : Spec K n hn) : 0 < tPhi φ := by
  have hm_pos : (0 : ℝ) < (Nat.choose n 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n)
  let upperPairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
  have ht_eq : tPhi φ = (1 / (n.choose 2 : ℝ)) * ∑ p ∈ upperPairs, specWeight φ p.1 p.2 := by
    dsimp [tPhi, upperPairs]
    congr 1
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
  rw [ht_eq]
  refine mul_pos (one_div_pos.mpr hm_pos) ?_
  let i0 : Fin n := ⟨0, by omega⟩
  have hstar := specWeight_star_ge_one hn φ i0
  let emb0 : Fin n ↪ Fin n × Fin n := ⟨fun j => (i0, j), fun _ _ h => (Prod.mk.inj h).2⟩
  have hsub : (Finset.univ.erase i0).map emb0 ⊆ upperPairs := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hp
    have hj_ne : j ≠ i0 := Finset.ne_of_mem_erase hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Nat.pos_of_ne_zero fun h0 => hj_ne (Fin.ext h0)⟩
  have hle_sum : ∑ j ∈ Finset.univ.erase i0, specWeight φ i0 j ≤
      ∑ p ∈ upperPairs, specWeight φ p.1 p.2 := by
    calc ∑ j ∈ Finset.univ.erase i0, specWeight φ i0 j
        = ∑ p ∈ (Finset.univ.erase i0).map emb0, specWeight φ p.1 p.2 := by
          rw [Finset.sum_map]; rfl
      _ ≤ ∑ p ∈ upperPairs, specWeight φ p.1 p.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
            (specWeight_bounds hn φ (Finset.mem_filter.mp hp).2.ne).1
  linarith

/-! ### 3. Weight-Induced Degeneration on `MME.TensorObj` -/

lemma degenerates_of_weights {K : Type u} [Field K] {d : ℕ}
    {κ : Fin d → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (coeff : (∀ i, κ i) → K)
    (w : ∀ i : Fin d, κ i → ℤ)
    (hmin : ∀ idx : (∀ i, κ i), coeff idx ≠ 0 → (0 : ℤ) ≤ ∑ i : Fin d, w i (idx i)) :
    let V : Fin d → Type u := fun i => κ i → K
    let X₀ : TensorObj K d :=
      { V := V
        t := ∑ idx : (∀ i, κ i),
          if ∑ i : Fin d, w i (idx i) = 0 then
            coeff idx • tprod K (fun i => (Pi.single (idx i) (1 : K) : V i))
          else 0 }
    let Y : TensorObj K d :=
      { V := V
        t := ∑ idx : (∀ i, κ i),
          coeff idx • tprod K (fun i => (Pi.single (idx i) (1 : K) : V i)) }
    Degenerates X₀ Y := by
  intro V X₀ Y
  let M : Fin d → ℕ := fun i => ∑ x : κ i, (w i x).natAbs
  have hM_ge : ∀ (i : Fin d) (x : κ i), (0 : ℤ) ≤ (M i : ℤ) + w i x := fun i x => by
    have h1 : (w i x).natAbs ≤ M i :=
      Finset.single_le_sum (f := fun y => (w i y).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
    have h2 : -(w i x).natAbs ≤ w i x := by omega
    omega
  let w' : ∀ i : Fin d, κ i → ℕ := fun i x => ((M i : ℤ) + w i x).toNat
  have hw'_coe : ∀ (i : Fin d) (x : κ i), (w' i x : ℤ) = (M i : ℤ) + w i x := fun i x =>
    Int.toNat_of_nonneg (hM_ge i x)
  let h₀ : ℕ := ∑ i : Fin d, M i
  have hsum_coe : ∀ idx : (∀ i, κ i),
      (∑ i : Fin d, w' i (idx i) : ℤ) = (h₀ : ℤ) + ∑ i : Fin d, w i (idx i) := fun idx => by
    push_cast [h₀]
    simp_rw [hw'_coe, Finset.sum_add_distrib]
  let E : ∀ (i : Fin d), κ i → V i →ₗ[K] V i := fun i x =>
    (LinearMap.proj x).smulRight (Pi.single x (1 : K))
  have hE_single : ∀ (i : Fin d) (x y : κ i),
      E i x (Pi.single y (1 : K) : V i) = if y = x then Pi.single x (1 : K) else 0 :=
    fun i x y => by
      change ((Pi.single y (1 : K) : κ i → K) x : K) • (Pi.single x (1 : K) : V i) = _
      rw [Pi.single_apply]
      split_ifs with h1 h2 h2
      · subst h1; simp
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · simp
  let Φ : PolyFamily X₀ Y :=
    { A := fun i => ∑ x : κ i, Finsupp.single (w' i x) (E i x) }
  have hΦ_single : ∀ (i : Fin d) (n : ℕ) (y : κ i),
      Φ.A i n (Pi.single y (1 : K) : V i) =
        if w' i y = n then (Pi.single y (1 : K) : V i) else 0 := fun i n y => by
    dsimp only [Φ]
    rw [Finsupp.coe_finsetSum, Finset.sum_apply, LinearMap.sum_apply]
    rw [Finset.sum_eq_single y]
    · rw [Finsupp.single_apply]
      split_ifs with hn
      · rw [hE_single, if_pos rfl]
      · simp
    · intro x _ hxy
      rw [Finsupp.single_apply]
      split_ifs with hn
      · rw [hE_single, if_neg hxy.symm]
      · simp
    · intro hy; exact absurd (Finset.mem_univ y) hy
  have hcoeff_eq : ∀ k : ℕ,
      Φ.coeff k = ∑ idx : (∀ i, κ i),
        if ∑ i : Fin d, w' i (idx i) = k then
          coeff idx • tprod K (fun i => (Pi.single (idx i) (1 : K) : V i))
        else 0 := fun k => by
    dsimp only [PolyFamily.coeff]
    have hY : Y.t = ∑ idx : (∀ i, κ i),
        coeff idx • tprod K (fun i => (Pi.single (idx i) (1 : K) : V i)) := rfl
    rw [hY]
    simp_rw [map_sum, map_smul, PiTensorProduct.map_tprod, hΦ_single]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun idx _ => ?_
    let j_idx : Fin d → ℕ := fun i => w' i (idx i)
    by_cases hk : ∑ i : Fin d, w' i (idx i) = k
    · rw [if_pos hk]
      have hmem : j_idx ∈ Finset.Nat.antidiagonalTuple d k :=
        Finset.Nat.mem_antidiagonalTuple.mpr hk
      rw [Finset.sum_eq_single j_idx]
      · congr 1
        refine congrArg (PiTensorProduct.tprod K) (funext fun i => if_pos rfl)
      · intro j _ hj
        have hex : ∃ i : Fin d, j_idx i ≠ j i := by
          by_contra hall; push Not at hall; exact hj (funext hall).symm
        obtain ⟨i₀, hi₀⟩ := hex
        rw [(PiTensorProduct.tprod K).map_coord_zero i₀ (if_neg hi₀), smul_zero]
      · intro hnot; exact absurd hmem hnot
    · rw [if_neg hk]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj_sum : ∑ i : Fin d, j i = k := Finset.Nat.mem_antidiagonalTuple.mp hj
      have hj_ne : j_idx ≠ j := fun h => hk (by simpa [j_idx, h] using hj_sum)
      have hex : ∃ i : Fin d, j_idx i ≠ j i := by
        by_contra hall; push Not at hall; exact hj_ne (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      rw [(PiTensorProduct.tprod K).map_coord_zero i₀ (if_neg hi₀), smul_zero]
  refine ⟨h₀, Φ, fun k hk => ?_, ?_⟩
  · rw [hcoeff_eq k]
    refine Finset.sum_eq_zero fun idx _ => ?_
    split_ifs with hsum
    · by_cases hc : coeff idx = 0
      · simp [hc]
      · have hge := hmin idx hc
        have hcoe := hsum_coe idx
        have hsumZ : (∑ i : Fin d, w' i (idx i) : ℤ) = (k : ℤ) := by exact_mod_cast hsum
        omega
    · rfl
  · rw [hcoeff_eq h₀]
    change (∑ idx : (∀ i, κ i), if ∑ i : Fin d, w' i (idx i) = h₀ then _ else 0) =
      ∑ idx : (∀ i, κ i), if ∑ i : Fin d, w i (idx i) = 0 then _ else 0
    refine Finset.sum_congr rfl fun idx _ => ?_
    have hiff : (∑ i : Fin d, w' i (idx i) = h₀) ↔ (∑ i : Fin d, w i (idx i) = 0) := by
      have hcoe := hsum_coe idx
      constructor <;> intro h
      · have hZ : (∑ i : Fin d, w' i (idx i) : ℤ) = (h₀ : ℤ) := by exact_mod_cast h
        omega
      · have hZ : (∑ i : Fin d, w' i (idx i) : ℤ) = (h₀ : ℤ) := by omega
        exact_mod_cast hZ
    exact if_congr hiff rfl rfl

/-! ### 4. `polyMulTensor` Properties and `lemma_4_2` -/

lemma polyMulTensor_ne_zero {K : Type u} [Field K] {n : ℕ} (hn : 1 < n)
    (a : Fin (n - 1) → ℕ) (ha : ∀ j, 0 < a j) :
    (polyMulTensor K n a).t ≠ 0 := by
  let b : ∀ d : Fin n, Module.Basis (Fin (polyDims a d)) K ((polyMulTensor K n a).V d) :=
    fun d => Pi.basisFun K (Fin (polyDims a d))
  let B := Basis.piTensorProduct b
  let i₀ : (j : Fin (n - 1)) → Fin (a j) := fun j => ⟨0, ha j⟩
  let p₀ : ∀ d : Fin n, Fin (polyDims a d) := polyIdx a i₀
  intro h0
  have hrep : B.repr (polyMulTensor K n a).t p₀ = 0 := by rw [h0, map_zero, Finsupp.zero_apply]
  have hsum : B.repr (polyMulTensor K n a).t p₀ = 1 := by
    change B.repr (∑ i : ((j : Fin (n - 1)) → Fin (a j)),
        tprod K (fun d => (Pi.single (polyIdx a i d) (1 : K) : Fin (polyDims a d) → K))) p₀ = 1
    rw [map_sum, Finsupp.finsetSum_apply]
    have hterm : ∀ i : ((j : Fin (n - 1)) → Fin (a j)),
        B.repr (tprod K (fun d => (Pi.single (polyIdx a i d) (1 : K) : Fin (polyDims a d) → K))) p₀ =
          if i = i₀ then 1 else 0 := fun i => by
      erw [Basis.piTensorProduct_repr_tprod_apply]
      have hfac : ∀ d : Fin n,
          (b d).repr (Pi.single (polyIdx a i d) (1 : K) : Fin (polyDims a d) → K) (p₀ d) =
            if polyIdx a i d = p₀ d then 1 else 0 := fun d => by
        dsimp [b]
        erw [Pi.basisFun_repr, Pi.single_apply]
        exact if_congr eq_comm rfl rfl
      simp_rw [hfac]
      by_cases h : i = i₀
      · subst h; simp [p₀]
      · rw [if_neg h]
        have hex : ∃ j : Fin (n - 1), i j ≠ i₀ j := by
          by_contra hall; push Not at hall; exact h (funext hall)
        obtain ⟨j, hj⟩ := hex
        refine Finset.prod_eq_zero (Finset.mem_univ ⟨j.1, by omega⟩) ?_
        have hne : polyIdx a i ⟨j.1, by omega⟩ ≠ p₀ ⟨j.1, by omega⟩ := by
          intro heq
          have hv := congrArg Fin.val heq
          dsimp only [p₀, polyIdx] at hv
          simp only [j.2, ↓reduceDIte] at hv
          exact hj (Fin.ext hv)
        rw [if_neg hne]
    simp_rw [hterm]
    simp
  rw [hrep] at hsum
  exact zero_ne_one hsum

lemma polyMulTensor_perm_iso {K : Type u} [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (σ : Equiv.Perm (Fin (n - 1))) (a : Fin (n - 1) → ℕ) :
    let τ : Equiv.Perm (Fin n) :=
      { toFun := fun d => if hd : d.1 < n - 1 then ⟨(σ.symm ⟨d.1, hd⟩).1, by omega⟩ else d
        invFun := fun d => if hd : d.1 < n - 1 then ⟨(σ ⟨d.1, hd⟩).1, by omega⟩ else d
        left_inv := fun d => by
          by_cases hd : d.1 < n - 1
          · simp [hd, (σ.symm ⟨d.1, hd⟩).2]
          · simp [hd]
        right_inv := fun d => by
          by_cases hd : d.1 < n - 1
          · simp [hd, (σ ⟨d.1, hd⟩).2]
          · simp [hd] }
    TensorObj.Isomorphic (TensorObj.permObj τ (polyMulTensor K n a))
      (polyMulTensor K n (a ∘ σ)) := by
  intro τ
  have hdim_eq : ∀ d : Fin n, polyDims (a ∘ σ) d = polyDims a (τ.symm d) := fun d => by
    dsimp only [polyDims, τ]
    by_cases hd : d.1 < n - 1
    · have hτd : (τ.symm d).1 = (σ ⟨d.1, hd⟩).1 := by dsimp [τ]; rw [dif_pos hd]
      have hτd_lt : (τ.symm d).1 < n - 1 := hτd ▸ (σ ⟨d.1, hd⟩).2
      rw [dif_pos hd, dif_pos hτd_lt]
      exact congrArg a (Fin.ext hτd.symm)
    · have hτd : τ.symm d = d := by dsimp [τ]; rw [dif_neg hd]
      rw [dif_neg hd, hτd, dif_neg hd]
      congr 1
      exact (Fintype.sum_equiv σ (fun j => a (σ j) - 1) (fun j => a j - 1) fun _ => rfl)
  let fwd : ∀ d : Fin n,
      (TensorObj.permObj τ (polyMulTensor K n a)).V d →ₗ[K] (polyMulTensor K n (a ∘ σ)).V d :=
    fun d =>
      { toFun := fun g x => g (Fin.cast (hdim_eq d) x)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  let bwd : ∀ d : Fin n,
      (polyMulTensor K n (a ∘ σ)).V d →ₗ[K] (TensorObj.permObj τ (polyMulTensor K n a)).V d :=
    fun d =>
      { toFun := fun g x => g (Fin.cast (hdim_eq d).symm x)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  let idxEquiv : ((j : Fin (n - 1)) → Fin ((a ∘ σ) j)) ≃ ((j : Fin (n - 1)) → Fin (a j)) :=
    { toFun := fun i j => Fin.cast (by simp) (i (σ.symm j))
      invFun := fun i j => i (σ j)
      left_inv := fun i => funext fun j => by
        ext; simp only [Fin.val_cast]; exact congrArg (fun x => (i x).1) (σ.symm_apply_apply j)
      right_inv := fun i => funext fun j => by
        ext; simp only [Fin.val_cast]; exact congrArg (fun x => (i x).1) (σ.apply_symm_apply j) }
  have hbwd_t : PiTensorProduct.map bwd (polyMulTensor K n (a ∘ σ)).t =
      (TensorObj.permObj τ (polyMulTensor K n a)).t := by
    change PiTensorProduct.map bwd
        (∑ i : ((j : Fin (n - 1)) → Fin ((a ∘ σ) j)),
          tprod K (fun d => (Pi.single (polyIdx (a ∘ σ) i d) (1 : K) : Fin (polyDims (a ∘ σ) d) → K))) =
      PiTensorProduct.reindex K (polyMulTensor K n a).V τ
        (∑ i : ((j : Fin (n - 1)) → Fin (a j)),
          tprod K (fun d => (Pi.single (polyIdx a i d) (1 : K) : Fin (polyDims a d) → K)))
    rw [map_sum, map_sum]
    refine Fintype.sum_equiv idxEquiv _ _ fun i => ?_
    erw [PiTensorProduct.map_tprod, PiTensorProduct.reindex_tprod]
    congr 1; funext d; funext x
    change (Pi.single (polyIdx (a ∘ σ) i d) (1 : K) : Fin (polyDims (a ∘ σ) d) → K)
        (Fin.cast (hdim_eq d).symm x) =
      (Pi.single (polyIdx a (idxEquiv i) (τ.symm d)) (1 : K) :
          Fin (polyDims a (τ.symm d)) → K) x
    have hidx_eq : Fin.cast (hdim_eq d) (polyIdx (a ∘ σ) i d) =
        polyIdx a (idxEquiv i) (τ.symm d) := by
      ext
      have hτ_symm : τ.symm d = if hd : d.1 < n - 1 then ⟨(σ ⟨d.1, hd⟩).1, by omega⟩ else d := rfl
      dsimp only [Fin.val_cast, polyIdx, idxEquiv]
      by_cases hd : d.1 < n - 1
      · have hτd : (τ.symm d).1 = (σ ⟨d.1, hd⟩).1 := by rw [hτ_symm, dif_pos hd]
        have hlt : (τ.symm d).1 < n - 1 := hτd ▸ (σ ⟨d.1, hd⟩).2
        rw [dif_pos hd, dif_pos hlt]
        have hsub : (⟨(τ.symm d).1, hlt⟩ : Fin (n - 1)) = σ ⟨d.1, hd⟩ := Fin.ext hτd
        rw [hsub]
        exact congrArg (fun x => (i x).1) (σ.symm_apply_apply ⟨d.1, hd⟩).symm
      · have hτd : τ.symm d = d := by rw [hτ_symm, dif_neg hd]
        rw [dif_neg hd, hτd, dif_neg hd]
        exact Fintype.sum_equiv σ (fun j => (i j : ℕ)) (fun j => (i (σ.symm j) : ℕ))
          fun j => congrArg (fun x => (i x).1) (σ.symm_apply_apply j).symm
    rw [← hidx_eq, Pi.single_apply, Pi.single_apply]
    have hiff : Fin.cast (hdim_eq d).symm x = polyIdx (a ∘ σ) i d ↔
        x = Fin.cast (hdim_eq d) (polyIdx (a ∘ σ) i d) := by
      constructor <;> intro h <;> ext <;> simpa using congrArg Fin.val h
    exact if_congr hiff rfl rfl
  refine ⟨⟨bwd, hbwd_t⟩, ⟨fwd, ?_⟩⟩
  rw [← hbwd_t, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
  have hid : (fun d => (fwd d).comp (bwd d)) =
      fun d => (LinearMap.id : (polyMulTensor K n (a ∘ σ)).V d →ₗ[K] _) := by
    funext d; ext g; funext x; change g (Fin.cast (hdim_eq d).symm (Fin.cast (hdim_eq d) x)) = g x
    simp
  rw [hid, PiTensorProduct.map_id, LinearMap.id_apply]

private def polyMulLastEdgeEquiv {n : ℕ} (hn3 : 3 ≤ n) {b : ℕ} (hb : 0 < b) (d : Fin n) :
    ((j : Fin n) → Fin (edgeDim ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ b d j)) ≃
      Fin (polyDims (Function.update (fun _ : Fin (n - 1) => 1) ⟨n - 2, by omega⟩ b) d) :=
  let u : Fin n := ⟨n - 2, by omega⟩
  let v : Fin n := ⟨n - 1, by omega⟩
  let a_b : Fin (n - 1) → ℕ := Function.update (fun _ => 1) ⟨n - 2, by omega⟩ b
  have huv : u ≠ v := fun h => by
    have := congrArg Fin.val h; dsimp [u, v] at this; omega
  have ha_b : ∀ j : Fin (n - 1), a_b j = if j.1 = n - 2 then b else 1 := fun j => by
    dsimp [a_b]
    by_cases hj : j = ⟨n - 2, by omega⟩
    · subst hj; simp
    · have hjv : j.1 ≠ n - 2 := fun h => hj (Fin.ext h)
      rw [Function.update_of_ne hj, if_neg hjv]
  have hout : 1 + ∑ j : Fin (n - 1), (a_b j - 1) = b := by
    rw [Finset.sum_eq_single ⟨n - 2, by omega⟩]
    · simp [ha_b]; omega
    · intro j _ hj
      have hjv : j.1 ≠ n - 2 := fun h => hj (Fin.ext h)
      simp [ha_b, hjv]
    · intro h; exact absurd (Finset.mem_univ _) h
  if hdu : d = u then
    have h1 : d.1 < n - 1 := by subst hdu; dsimp [u]; omega
    have hP : polyDims a_b d = b := by
      dsimp [polyDims]; rw [dif_pos h1, ha_b]; simp [hdu, u]
    have hE : ∀ j : Fin n, edgeDim u v b d j = if j = v then b else 1 := fun j => by
      dsimp [edgeDim]; subst hdu
      by_cases hjv : j = v
      · simp [hjv]
      · have hne2 : ¬ (u = v ∧ j = u) := fun h => huv h.1
        simp [hne2, hjv]
    { toFun := fun p => Fin.cast hP.symm (Fin.cast (by rw [hE v, if_pos rfl]) (p v))
      invFun := fun x j =>
        if hjv : j = v then Fin.cast (by rw [hjv, hE v, if_pos rfl]) (Fin.cast hP x)
        else ⟨0, by rw [hE j, if_neg hjv]; omega⟩
      left_inv := fun p => by
        funext j; ext
        by_cases hjv : j = v
        · subst hjv; simp
        · have hdim1 : edgeDim u v b d j = 1 := by rw [hE j, if_neg hjv]
          have hp := Nat.lt_of_lt_of_eq (p j).2 hdim1
          simp [hjv]; omega
      right_inv := fun x => by ext; simp }
  else if hdv : d = v then
    have h1 : ¬ d.1 < n - 1 := by subst hdv; dsimp [v]; omega
    have hP : polyDims a_b d = b := by dsimp [polyDims]; rw [dif_neg h1, hout]
    have hE : ∀ j : Fin n, edgeDim u v b d j = if j = u then b else 1 := fun j => by
      dsimp [edgeDim]; subst hdv
      by_cases hju : j = u
      · simp [hju]
      · have hne1 : ¬ (v = u ∧ j = v) := fun h => huv h.1.symm
        simp [hne1, hju]
    { toFun := fun p => Fin.cast hP.symm (Fin.cast (by rw [hE u, if_pos rfl]) (p u))
      invFun := fun x j =>
        if hju : j = u then Fin.cast (by rw [hju, hE u, if_pos rfl]) (Fin.cast hP x)
        else ⟨0, by rw [hE j, if_neg hju]; omega⟩
      left_inv := fun p => by
        funext j; ext
        by_cases hju : j = u
        · subst hju; simp
        · have hdim1 : edgeDim u v b d j = 1 := by rw [hE j, if_neg hju]
          have hp := Nat.lt_of_lt_of_eq (p j).2 hdim1
          simp [hju]; omega
      right_inv := fun x => by ext; simp }
  else
    have h1 : d.1 < n - 1 := by
      have := d.2; have hnv : d.1 ≠ n - 1 := fun h => hdv (Fin.ext h); omega
    have hnu : d.1 ≠ n - 2 := fun h => hdu (Fin.ext h)
    have hP : polyDims a_b d = 1 := by dsimp [polyDims]; rw [dif_pos h1, ha_b, if_neg hnu]
    have hE : ∀ j : Fin n, edgeDim u v b d j = 1 := fun j => by
      simp [edgeDim, hdu, hdv]
    { toFun := fun _ => Fin.cast hP.symm 0
      invFun := fun _ _ => Fin.cast (hE _).symm 0
      left_inv := fun p => by
        funext j; ext
        have hp := Nat.lt_of_lt_of_eq (p j).2 (hE j)
        simp; omega
      right_inv := fun x => by
        ext
        have hx := Nat.lt_of_lt_of_eq x.2 hP
        simp; omega }

lemma polyMulTensor_last_edge_iso {K : Type u} [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    {b : ℕ} (hb : 0 < b) :
    TensorObj.Isomorphic
      (polyMulTensor K n (Function.update (fun _ => 1) ⟨n - 2, by omega⟩ b))
      (edgeTensor K ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ b) := by
  let u : Fin n := ⟨n - 2, by omega⟩
  let v : Fin n := ⟨n - 1, by omega⟩
  let a_b : Fin (n - 1) → ℕ := Function.update (fun _ => 1) ⟨n - 2, by omega⟩ b
  have huv : u ≠ v := fun h => by
    have := congrArg Fin.val h; dsimp [u, v] at this; omega
  have ha_b : ∀ j : Fin (n - 1), a_b j = if j.1 = n - 2 then b else 1 := fun j => by
    dsimp [a_b]
    by_cases hj : j = ⟨n - 2, by omega⟩
    · subst hj; simp
    · have hjv : j.1 ≠ n - 2 := fun h => hj (Fin.ext h)
      rw [Function.update_of_ne hj, if_neg hjv]
  let hdim_eq : ∀ d : Fin n,
      ((j : Fin n) → Fin (edgeDim u v b d j)) ≃ Fin (polyDims a_b d) :=
    polyMulLastEdgeEquiv hn3 hb
  let fwd : ∀ d : Fin n, (edgeTensor K u v b).V d →ₗ[K] (polyMulTensor K n a_b).V d := fun d =>
    { toFun := fun g x => g ((hdim_eq d).symm x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let bwd : ∀ d : Fin n, (polyMulTensor K n a_b).V d →ₗ[K] (edgeTensor K u v b).V d := fun d =>
    { toFun := fun g p => g (hdim_eq d p)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let iEquiv : Fin b ≃ ((j : Fin (n - 1)) → Fin (a_b j)) :=
    { toFun := fun c j =>
        if hj : j.1 = n - 2 then Fin.cast (by rw [ha_b j, if_pos hj]) c
        else ⟨0, by rw [ha_b j, if_neg hj]; omega⟩
      invFun := fun i => Fin.cast (by rw [ha_b ⟨n - 2, by omega⟩, if_pos rfl]) (i ⟨n - 2, by omega⟩)
      left_inv := fun c => by ext; simp
      right_inv := fun i => by
        funext j; ext
        by_cases hj : j.1 = n - 2
        · have hj_eq : j = ⟨n - 2, by omega⟩ := Fin.ext hj
          simp only [hj, ↓reduceDIte, Fin.val_cast]
          exact congrArg (fun x => (i x).1) hj_eq.symm
        · have hdim1 : a_b j = 1 := by rw [ha_b j, if_neg hj]
          have hi := Nat.lt_of_lt_of_eq (i j).2 hdim1
          simp [hj]; omega }
  have hlab_eq : ∀ (c : Fin b) (d : Fin n),
      hdim_eq d (edgeLab' u v c d) = polyIdx a_b (iEquiv c) d := fun c d => by
    ext
    dsimp only [hdim_eq, polyMulLastEdgeEquiv]
    by_cases hdu : d = u
    · have hlhs : (hdim_eq d (edgeLab' u v c d)).1 = c.1 := by
        dsimp only [hdim_eq, polyMulLastEdgeEquiv]
        rw [dif_pos hdu]
        change (edgeLab' u v c d v).1 = c.1
        dsimp only [edgeLab']
        rw [dif_pos (⟨hdu, rfl⟩ : d = u ∧ v = v)]
        rfl
      have h1 : d.1 < n - 1 := by subst hdu; dsimp [u]; omega
      have hd_eq : d.1 = n - 2 := by subst hdu; rfl
      erw [hlhs]
      dsimp only [polyIdx]
      rw [dif_pos h1]
      simp [iEquiv, hd_eq]
    · by_cases hdv : d = v
      · have hlhs : (hdim_eq d (edgeLab' u v c d)).1 = c.1 := by
          dsimp only [hdim_eq, polyMulLastEdgeEquiv]
          rw [dif_neg hdu, dif_pos hdv]
          change (edgeLab' u v c d u).1 = c.1
          have hni : ¬ (d = u ∧ u = v) := fun h => hdu h.1
          dsimp only [edgeLab']
          rw [dif_neg hni, dif_pos (⟨hdv, rfl⟩ : d = v ∧ u = u)]
          rfl
        have h1 : ¬ d.1 < n - 1 := by subst hdv; dsimp [v]; omega
        erw [hlhs]
        simp only [polyIdx, dif_neg h1]
        rw [Finset.sum_eq_single ⟨n - 2, by omega⟩]
        · simp [iEquiv]
        · intro j _ hj
          have hjv : j.1 ≠ n - 2 := fun h => hj (Fin.ext h)
          simp [iEquiv, hjv]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dif_neg hdu, dif_neg hdv]
        have h1 : d.1 < n - 1 := by
          have := d.2; have hnv : d.1 ≠ n - 1 := fun h => hdv (Fin.ext h); omega
        have hnu : d.1 ≠ n - 2 := fun h => hdu (Fin.ext h)
        simp [polyIdx, h1, iEquiv, hnu]
  have hfwd_t : PiTensorProduct.map fwd (edgeTensor K u v b).t = (polyMulTensor K n a_b).t := by
    rw [edgeTensor_t_eq' u v huv]
    change PiTensorProduct.map fwd (∑ c : Fin b, tprod K (eEdge' (K := K) u v c)) =
      ∑ i : ((j : Fin (n - 1)) → Fin (a_b j)),
        tprod K (fun d => (Pi.single (polyIdx a_b i d) (1 : K) : Fin (polyDims a_b d) → K))
    rw [map_sum]
    refine Fintype.sum_equiv iEquiv _ _ fun c => ?_
    rw [PiTensorProduct.map_tprod]
    congr 1; funext d; funext x
    change (Pi.single (edgeLab' u v c d) (1 : K) :
        ((j : Fin n) → Fin (edgeDim u v b d j)) → K) ((hdim_eq d).symm x) =
      (Pi.single (polyIdx a_b (iEquiv c) d) (1 : K) : Fin (polyDims a_b d) → K) x
    rw [← hlab_eq c d, Pi.single_apply, Pi.single_apply]
    exact if_congr (Equiv.symm_apply_eq (hdim_eq d)) rfl rfl
  refine ⟨⟨fwd, hfwd_t⟩, ⟨bwd, ?_⟩⟩
  rw [← hfwd_t, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
  have hid : (fun d => (bwd d).comp (fwd d)) =
      fun d => (LinearMap.id : (edgeTensor K u v b).V d →ₗ[K] _) := by
    funext d; ext g; funext p; change g ((hdim_eq d).symm (hdim_eq d p)) = g p; simp
  rw [hid, PiTensorProduct.map_id, LinearMap.id_apply]

theorem lem_profile_basic {K : Type u} [Field K] {n : ℕ} (hn : 1 < n) (hn3 : 3 ≤ n)
    (φ : Spec K n hn) :
    (∀ a : Fin (n - 1) → ℕ, (∀ j, 0 < a j) → 0 < profile φ a) ∧
    (∀ (σ : Equiv.Perm (Fin (n - 1))) (a : Fin (n - 1) → ℕ), (∀ j, 0 < a j) →
      profile φ (a ∘ σ) = profile φ a) ∧
    (∀ b : ℕ, 0 < b →
      profile φ (Function.update (fun _ => 1) ⟨n - 2, by omega⟩ b) = (b : ℝ)) ∧
    (∀ a : Fin (n - 1) → ℕ, (∀ j, 0 < a j) →
      profile φ a ≤ ((1 + ∑ j, (a j - 1) : ℕ) : ℝ) ^ (1 / tPhi φ)) := by
  have ht_pos : 0 < tPhi φ := tPhi_pos hn hn3 φ
  have hnf_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hfac_ge1 : ∀ (a : Fin (n - 1) → ℕ) (ha : ∀ j, 0 < a j) (π : Equiv.Perm (Fin n)),
      1 ≤ permuteSpectralPoint φ π (TensorQ.toQ (polyMulTensor K n a)) := fun a ha π => by
    rw [permuteSpectralPoint_toQ]
    refine spec_apply_ge_one_of_t_ne_zero (K := K) hn φ _ ?_
    intro h0
    apply polyMulTensor_ne_zero (K := K) hn a ha
    have hre := congrArg (PiTensorProduct.reindex K (polyMulTensor K n a).V π).symm h0
    simpa using hre
  refine ⟨fun a ha => ?_, fun σ a ha => ?_, fun b hb => ?_, fun a ha => ?_⟩
  · dsimp [profile]
    refine Real.rpow_pos_of_pos (Finset.prod_pos fun π _ => ?_) _
    have := hfac_ge1 a ha π
    rw [permuteSpectralPoint_toQ] at this
    linarith
  · dsimp only [profile]
    congr 1
    let τ : Equiv.Perm (Fin n) :=
      { toFun := fun d => if hd : d.1 < n - 1 then ⟨(σ.symm ⟨d.1, hd⟩).1, by omega⟩ else d
        invFun := fun d => if hd : d.1 < n - 1 then ⟨(σ ⟨d.1, hd⟩).1, by omega⟩ else d
        left_inv := fun d => by
          by_cases hd : d.1 < n - 1
          · simp [hd, (σ.symm ⟨d.1, hd⟩).2]
          · simp [hd]
        right_inv := fun d => by
          by_cases hd : d.1 < n - 1
          · simp [hd, (σ ⟨d.1, hd⟩).2]
          · simp [hd] }
    have hperm_iso := polyMulTensor_perm_iso (K := K) hn3 σ a
    have hterm : ∀ π : Equiv.Perm (Fin n),
        φ (TensorQ.toQ (TensorObj.permObj π (polyMulTensor K n (a ∘ σ)))) =
          φ (TensorQ.toQ (TensorObj.permObj (π * τ) (polyMulTensor K n a))) := fun π => by
      congr 1
      have h1 : TensorObj.Isomorphic (TensorObj.permObj π (polyMulTensor K n (a ∘ σ)))
          (TensorObj.permObj π (TensorObj.permObj τ (polyMulTensor K n a))) :=
        TensorObj.permObj_isomorphic π hperm_iso.symm
      exact Quotient.sound (h1.trans (permObj_comp_iso π τ (polyMulTensor K n a)))
    simp_rw [hterm]
    exact Fintype.prod_equiv (Equiv.mulRight τ)
      (fun π => φ (TensorQ.toQ (TensorObj.permObj (π * τ) (polyMulTensor K n a))))
      (fun π => φ (TensorQ.toQ (TensorObj.permObj π (polyMulTensor K n a))))
      fun _ => rfl
  · set a_b := Function.update (fun _ : Fin (n - 1) => 1) ⟨n - 2, by omega⟩ b
    let u₀ : Fin n := ⟨n - 2, by omega⟩
    let v₀ : Fin n := ⟨n - 1, by omega⟩
    have huv₀ : u₀ ≠ v₀ := fun h => by
      have := congrArg Fin.val h; dsimp [u₀, v₀] at this; omega
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    have hprod_eq : (∏ π : Equiv.Perm (Fin n),
        φ (TensorQ.toQ (TensorObj.permObj π (polyMulTensor K n a_b)))) =
        (b : ℝ) ^ ((n.factorial : ℝ) * tPhi φ) := by
      have h1 : ∀ π : Equiv.Perm (Fin n),
          φ (TensorQ.toQ (TensorObj.permObj π (polyMulTensor K n a_b))) =
            (b : ℝ) ^ specWeight (permuteSpectralPoint φ π) u₀ v₀ := fun π => by
        rw [← permuteSpectralPoint_toQ]
        have hisoQ : TensorQ.toQ (polyMulTensor K n a_b) = TensorQ.toQ (edgeTensor K u₀ v₀ b) :=
          Quotient.sound (polyMulTensor_last_edge_iso (K := K) hn3 hb)
        rw [hisoQ]
        exact spec_edgeTensor_pow hn (permuteSpectralPoint φ π) huv₀ hb
      simp_rw [h1, ← Real.rpow_sum_of_pos hb_pos, sum_perm_specWeight hn hn3 φ huv₀]
    dsimp only [profile]
    rw [hprod_eq, ← Real.rpow_mul hb_pos.le,
      mul_one_div_cancel (mul_pos hnf_pos ht_pos).ne', Real.rpow_one]
  · set D := 1 + ∑ j, (a j - 1)
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hdeg : Degenerates (polyMulTensor K n a) (TensorObj.diagObj K n D) :=
      (GTCP34Sol.lemma_3_2 hn a ha).2.1
    have hle_D : ∀ π : Equiv.Perm (Fin n),
        φ (TensorQ.toQ (TensorObj.permObj π (polyMulTensor K n a))) ≤ (D : ℝ) := fun π => by
      have hφ := GTCP34Sol.degenerates_spec_le hn hdeg (permuteSpectralPoint φ π)
      rw [permuteSpectralPoint_toQ, ← TensorQ.natCast_eq, map_natCast] at hφ
      exact hφ
    have hprod_le : (∏ π : Equiv.Perm (Fin n),
        φ (TensorQ.toQ (TensorObj.permObj π (polyMulTensor K n a)))) ≤ (D : ℝ) ^ n.factorial := by
      have hs_le : ∀ s : Finset (Equiv.Perm (Fin n)),
          (∏ π ∈ s, φ (TensorQ.toQ (TensorObj.permObj π (polyMulTensor K n a)))) ≤ (D : ℝ) ^ s.card := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert π s hπ ih =>
          rw [Finset.prod_insert hπ, Finset.card_insert_of_notMem hπ, pow_succ']
          exact mul_le_mul (hle_D π) ih
            (Finset.prod_nonneg fun q _ => MME.AsymptoticSpectrumPoint.nonneg φ _) hD_pos.le
      simpa [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] using hs_le Finset.univ
    dsimp [profile]
    calc (∏ π : Equiv.Perm (Fin n),
          φ (TensorQ.toQ (TensorObj.permObj π (polyMulTensor K n a)))) ^
            (1 / ((n.factorial : ℝ) * tPhi φ))
        ≤ ((D : ℝ) ^ n.factorial) ^ (1 / ((n.factorial : ℝ) * tPhi φ)) :=
          Real.rpow_le_rpow
            (Finset.prod_nonneg fun π _ => MME.AsymptoticSpectrumPoint.nonneg φ _)
            hprod_le (by positivity)
      _ = (D : ℝ) ^ (1 / tPhi φ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]
          congr 1
          field_simp [hnf_pos.ne', ht_pos.ne']

end GTCP4Base

namespace GTCP45

open MME GraphTensorCP GTCP4Base

/-! ### 5. Binary Splitting Matrices and Concavity Degeneration (`lemma_4_4`, `lemma_4_5`) -/

def bsMat (K : Type u) [CommRing K] (d : ℕ) :
    Matrix (Fin ((d + 1) * 2)) (Fin ((d + 2) + d)) K :=
  Matrix.of fun row col =>
    let p := finProdFinEquiv.symm row
    match finSumFinEquiv.symm col with
    | .inl r =>
      if r.1 ≤ d then
        if p.2.1 = 0 ∧ p.1.1 = r.1 then 1 else 0
      else
        if p.2.1 = 1 ∧ p.1.1 = d then 1 else 0
    | .inr j =>
      if p.2.1 = 1 ∧ p.1.1 = j.1 then 1
      else if p.2.1 = 0 ∧ p.1.1 = j.1 + 1 then -1
      else 0

def bsInvMat (K : Type u) [CommRing K] (d : ℕ) :
    Matrix (Fin ((d + 2) + d)) (Fin ((d + 1) * 2)) K :=
  Matrix.of fun row col =>
    let p := finProdFinEquiv.symm col
    match finSumFinEquiv.symm row with
    | .inl r =>
      if p.2.1 = 0 then
        if r.1 = p.1.1 then 1 else 0
      else
        if r.1 = p.1.1 + 1 then 1 else 0
    | .inr j =>
      if p.2.1 = 1 ∧ j.1 = p.1.1 then 1 else 0

lemma bsMat_inl (K : Type u) [CommRing K] (d : ℕ)
    (row : Fin ((d + 1) * 2)) (r : Fin (d + 2)) :
    bsMat K d row (finSumFinEquiv (.inl r)) =
      let p := finProdFinEquiv.symm row
      if r.1 ≤ d then (if p.2.1 = 0 ∧ p.1.1 = r.1 then 1 else 0)
      else (if p.2.1 = 1 ∧ p.1.1 = d then 1 else 0) := by
  rw [bsMat, Matrix.of_apply, Equiv.symm_apply_apply]

lemma bsMat_inr (K : Type u) [CommRing K] (d : ℕ)
    (row : Fin ((d + 1) * 2)) (j : Fin d) :
    bsMat K d row (finSumFinEquiv (.inr j)) =
      let p := finProdFinEquiv.symm row
      if p.2.1 = 1 ∧ p.1.1 = j.1 then 1
      else if p.2.1 = 0 ∧ p.1.1 = j.1 + 1 then -1
      else 0 := by
  rw [bsMat, Matrix.of_apply, Equiv.symm_apply_apply]

lemma bsInvMat_inl (K : Type u) [CommRing K] (d : ℕ)
    (r : Fin (d + 2)) (col : Fin ((d + 1) * 2)) :
    bsInvMat K d (finSumFinEquiv (.inl r)) col =
      let p := finProdFinEquiv.symm col
      if p.2.1 = 0 then (if r.1 = p.1.1 then 1 else 0)
      else (if r.1 = p.1.1 + 1 then 1 else 0) := by
  rw [bsInvMat, Matrix.of_apply, Equiv.symm_apply_apply]

lemma bsInvMat_inr (K : Type u) [CommRing K] (d : ℕ)
    (j : Fin d) (col : Fin ((d + 1) * 2)) :
    bsInvMat K d (finSumFinEquiv (.inr j)) col =
      let p := finProdFinEquiv.symm col
      if p.2.1 = 1 ∧ j.1 = p.1.1 then 1 else 0 := by
  rw [bsInvMat, Matrix.of_apply, Equiv.symm_apply_apply]

lemma bs_4case_eval (K : Type u) [CommRing K] {d_in d_out t_sh : ℕ}
    (ht_le : d_in + t_sh ≤ d_out)
    (u_sum : Fin (d_in + 2) ⊕ Fin d_in) (v_sum : Fin (d_out + 2) ⊕ Fin d_out) :
    (∑ i' : Fin (d_in + 1), ∑ α : Fin 2,
      bsMat K d_in (finProdFinEquiv (i', α)) (finSumFinEquiv u_sum) *
        bsInvMat K d_out (finSumFinEquiv v_sum)
          (finProdFinEquiv (⟨i'.1 + t_sh, by have := i'.2; omega⟩, α))) =
      match u_sum, v_sum with
      | .inl i, .inl r => if r.1 = i.1 + t_sh then 1 else 0
      | .inr _, .inl _ => 0
      | .inr j, .inr r => if r.1 = j.1 + t_sh then 1 else 0
      | .inl i, .inr r =>
        if i.1 = d_in + 1 ∧ d_in + t_sh < d_out ∧ r.1 = d_in + t_sh then 1 else 0 := by
  rcases u_sum with i | j <;> rcases v_sum with r | r <;> dsimp only
  · by_cases hi_le : i.1 ≤ d_in
    · rw [Finset.sum_eq_single ⟨i.1, by omega⟩]
      · rw [Fin.sum_univ_two, bsMat_inl, bsInvMat_inl, bsMat_inl, bsInvMat_inl]
        dsimp only
        simp only [Equiv.symm_apply_apply, if_pos hi_le, Fin.val_zero, Fin.val_one,
          true_and, and_self, ↓reduceIte, one_ne_zero, false_and, one_mul, zero_mul, add_zero]
      · intro i' _ hi_ne
        rw [Fin.sum_univ_two, bsMat_inl, bsMat_inl]
        dsimp only
        have hne : i'.1 ≠ i.1 := Fin.val_ne_of_ne hi_ne
        simp [hi_le, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hi_eq : i.1 = d_in + 1 := by have := i.2; omega
      rw [Finset.sum_eq_single ⟨d_in, by omega⟩]
      · rw [Fin.sum_univ_two, bsMat_inl, bsInvMat_inl, bsMat_inl, bsInvMat_inl]
        dsimp only
        simp only [Equiv.symm_apply_apply, if_neg hi_le, Fin.val_zero, Fin.val_one,
          zero_ne_one, one_ne_zero, false_and, ↓reduceIte, and_self, zero_mul, one_mul, zero_add]
        have h1 : (r.1 = d_in + t_sh + 1) ↔ (r.1 = i.1 + t_sh) := by omega
        by_cases hc : r.1 = d_in + t_sh + 1
        · rw [if_pos hc, if_pos (h1.mp hc)]
        · rw [if_neg hc, if_neg (mt h1.mpr hc)]
      · intro i' _ hi_ne
        rw [Fin.sum_univ_two, bsMat_inl, bsMat_inl]
        dsimp only
        have hne : i'.1 ≠ d_in := Fin.val_ne_of_ne hi_ne
        simp [hi_le, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  · by_cases hi_le : i.1 ≤ d_in
    · have hnot : ¬ (i.1 = d_in + 1 ∧ d_in + t_sh < d_out ∧ r.1 = d_in + t_sh) := by omega
      rw [if_neg hnot]
      refine Finset.sum_eq_zero fun i' _ => ?_
      rw [Fin.sum_univ_two, bsMat_inl, bsInvMat_inr, bsMat_inl, bsInvMat_inr]
      dsimp only
      simp [hi_le]
    · have hi_eq : i.1 = d_in + 1 := by have := i.2; omega
      rw [Finset.sum_eq_single ⟨d_in, by omega⟩]
      · rw [Fin.sum_univ_two, bsMat_inl, bsInvMat_inr, bsMat_inl, bsInvMat_inr]
        dsimp only
        simp only [Equiv.symm_apply_apply, if_neg hi_le, Fin.val_zero, Fin.val_one,
          zero_ne_one, false_and, ↓reduceIte, and_self, zero_mul, one_mul, zero_add, true_and]
        have hr_lt : r.1 < d_out := r.2
        have hiff : (r.1 = d_in + t_sh) ↔
            (i.1 = d_in + 1 ∧ d_in + t_sh < d_out ∧ r.1 = d_in + t_sh) := by
          constructor <;> intro h <;> omega
        by_cases hc : r.1 = d_in + t_sh
        · rw [if_pos hc, if_pos (hiff.mp hc)]
        · rw [if_neg hc, if_neg (mt hiff.mpr hc)]
      · intro i' _ hi_ne
        rw [Fin.sum_univ_two, bsMat_inl, bsMat_inl]
        dsimp only
        have hne : i'.1 ≠ d_in := Fin.val_ne_of_ne hi_ne
        simp [hi_le, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  · have hsplit : ∀ i' : Fin (d_in + 1),
        ∑ α : Fin 2,
          bsMat K d_in (finProdFinEquiv (i', α)) (finSumFinEquiv (.inr j)) *
            bsInvMat K d_out (finSumFinEquiv (.inl r))
              (finProdFinEquiv (⟨i'.1 + t_sh, by have := i'.2; omega⟩, α)) =
          (if i'.1 = j.1 + 1 ∧ r.1 = j.1 + 1 + t_sh then (-1 : K) else 0) +
          (if i'.1 = j.1 ∧ r.1 = j.1 + 1 + t_sh then (1 : K) else 0) := by
      intro i'
      rw [Fin.sum_univ_two, bsMat_inr, bsInvMat_inl, bsMat_inr, bsInvMat_inl]
      dsimp only
      simp only [Equiv.symm_apply_apply, Fin.val_zero, Fin.val_one, zero_ne_one,
        false_and, ↓reduceIte, true_and, one_ne_zero]
      by_cases h1 : i'.1 = j.1 + 1 <;> by_cases h2 : i'.1 = j.1 <;>
        by_cases h3 : r.1 = j.1 + 1 + t_sh
      all_goals try (exfalso; omega)
      · rw [if_pos (show r.1 = i'.1 + t_sh by omega)]; simp [h1, h3]
      · rw [if_neg (show r.1 ≠ i'.1 + t_sh by omega)]; simp [h1, h3]
      · rw [if_pos (show r.1 = i'.1 + t_sh + 1 by omega)]; simp [h2, h3]
      · rw [if_neg (show r.1 ≠ i'.1 + t_sh + 1 by omega)]; simp [h2, h3]
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hs1 : ∑ i' : Fin (d_in + 1),
        (if i'.1 = j.1 + 1 ∧ r.1 = j.1 + 1 + t_sh then (-1 : K) else 0) =
        if r.1 = j.1 + 1 + t_sh then -1 else 0 := by
      rw [Finset.sum_eq_single ⟨j.1 + 1, by have := j.2; omega⟩]
      · simp
      · intro i' _ hi; simp [Fin.val_ne_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hs2 : ∑ i' : Fin (d_in + 1),
        (if i'.1 = j.1 ∧ r.1 = j.1 + 1 + t_sh then (1 : K) else 0) =
        if r.1 = j.1 + 1 + t_sh then 1 else 0 := by
      rw [Finset.sum_eq_single ⟨j.1, by have := j.2; omega⟩]
      · simp
      · intro i' _ hi; simp [Fin.val_ne_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hs1, hs2]; split_ifs <;> ring
  · rw [Finset.sum_eq_single ⟨j.1, by have := j.2; omega⟩]
    · rw [Fin.sum_univ_two, bsMat_inr, bsInvMat_inr, bsMat_inr, bsInvMat_inr]
      dsimp only; simp
    · intro i' _ hi_ne
      rw [Fin.sum_univ_two, bsMat_inr, bsInvMat_inr, bsMat_inr, bsInvMat_inr]
      dsimp only
      have hne : i'.1 ≠ j.1 := Fin.val_ne_of_ne hi_ne
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

private def concExtendLast {n : ℕ} (a_sh : Fin (n - 2) → ℕ) (x : ℕ) : Fin (n - 1) → ℕ :=
  fun j => if hj : j.1 < n - 2 then a_sh ⟨j.1, hj⟩ else x

private def concTgtDims {n : ℕ} (hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ) (b : ℕ) : Fin n → ℕ :=
  let u : Fin n := ⟨n - 2, by omega⟩
  let S_deg : ℕ := ∑ j : Fin (n - 2), (a_sh j - 1)
  let d_in : ℕ := b - 1
  let d_out : ℕ := S_deg + b - 1
  fun d =>
    if hd : d.1 < n - 2 then a_sh ⟨d.1, hd⟩
    else if d = u then (d_in + 2) + d_in
    else (d_out + 2) + d_out

private lemma concTgtDims_u {n : ℕ} (hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ) (b : ℕ) :
    concTgtDims hn3 a_sh b ⟨n - 2, by omega⟩ = ((b - 1) + 2) + (b - 1) := by
  dsimp [concTgtDims]; rw [dif_neg (by omega), if_pos rfl]

private lemma concTgtDims_v {n : ℕ} (hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ) (b : ℕ) :
    concTgtDims hn3 a_sh b ⟨n - 1, by omega⟩ =
      (((∑ j : Fin (n - 2), (a_sh j - 1)) + b - 1) + 2) +
      ((∑ j : Fin (n - 2), (a_sh j - 1)) + b - 1) := by
  have huv : (⟨n - 2, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h => by
    simp only [Fin.mk.injEq] at h; omega
  have hnot : ¬ (⟨n - 1, by omega⟩ : Fin n).1 < n - 2 := by dsimp; omega
  dsimp [concTgtDims]; rw [dif_neg hnot, if_neg huv.symm]

private def concW {n : ℕ} (hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ) (b : ℕ) :
    ∀ d : Fin n, Fin (concTgtDims hn3 a_sh b d) → ℤ :=
  let u : Fin n := ⟨n - 2, by omega⟩
  let v : Fin n := ⟨n - 1, by omega⟩
  let S_deg : ℕ := ∑ j : Fin (n - 2), (a_sh j - 1)
  let d_in : ℕ := b - 1
  let d_out : ℕ := S_deg + b - 1
  fun d x =>
    if hdu : d = u then
      match (finSumFinEquiv (m := d_in + 2) (n := d_in)).symm
          (Fin.cast (hdu ▸ concTgtDims_u hn3 a_sh b) x) with
      | .inl _ => 0
      | .inr _ => -1
    else if hdv : d = v then
      match (finSumFinEquiv (m := d_out + 2) (n := d_out)).symm
          (Fin.cast (hdv ▸ concTgtDims_v hn3 a_sh b) x) with
      | .inl _ => 0
      | .inr _ => 1
    else 0

private lemma concW_ne {n : ℕ} (hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ) (b : ℕ)
    {d : Fin n} (hdu : d ≠ ⟨n - 2, by omega⟩) (hdv : d ≠ ⟨n - 1, by omega⟩)
    (x : Fin (concTgtDims hn3 a_sh b d)) :
    concW hn3 a_sh b d x = 0 := by
  dsimp only [concW]; rw [dif_neg hdu, dif_neg hdv]

private lemma concW_u {n : ℕ} (hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ) (b : ℕ)
    (x : Fin (concTgtDims hn3 a_sh b ⟨n - 2, by omega⟩)) :
    concW hn3 a_sh b ⟨n - 2, by omega⟩ x =
      match (finSumFinEquiv (m := (b - 1) + 2) (n := b - 1)).symm
          (Fin.cast (concTgtDims_u hn3 a_sh b) x) with
      | .inl _ => 0
      | .inr _ => -1 := by
  dsimp only [concW]; rw [dif_pos rfl]
  have hcast : ∀ (h1 h2 : concTgtDims hn3 a_sh b ⟨n - 2, by omega⟩ = ((b - 1) + 2) + (b - 1)),
      Fin.cast h1 x = Fin.cast h2 x := fun _ _ => rfl
  rw [hcast _ (concTgtDims_u hn3 a_sh b)]
  cases (finSumFinEquiv (m := (b - 1) + 2) (n := b - 1)).symm
    (Fin.cast (concTgtDims_u hn3 a_sh b) x) <;> rfl

private lemma concW_v {n : ℕ} (hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ) (b : ℕ)
    (x : Fin (concTgtDims hn3 a_sh b ⟨n - 1, by omega⟩)) :
    concW hn3 a_sh b ⟨n - 1, by omega⟩ x =
      match (finSumFinEquiv (m := ((∑ j : Fin (n - 2), (a_sh j - 1)) + b - 1) + 2)
          (n := (∑ j : Fin (n - 2), (a_sh j - 1)) + b - 1)).symm
          (Fin.cast (concTgtDims_v hn3 a_sh b) x) with
      | .inl _ => 0
      | .inr _ => 1 := by
  have huv : (⟨n - 2, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h => by
    simp only [Fin.mk.injEq] at h; omega
  dsimp only [concW]; rw [dif_neg huv.symm, dif_pos rfl]
  have hcast : ∀ (h1 h2 : concTgtDims hn3 a_sh b ⟨n - 1, by omega⟩ =
      (((∑ j : Fin (n - 2), (a_sh j - 1)) + b - 1) + 2) +
      ((∑ j : Fin (n - 2), (a_sh j - 1)) + b - 1)),
      Fin.cast h1 x = Fin.cast h2 x := fun _ _ => rfl
  rw [hcast _ (concTgtDims_v hn3 a_sh b)]
  cases (finSumFinEquiv (m := ((∑ j : Fin (n - 2), (a_sh j - 1)) + b - 1) + 2)
      (n := (∑ j : Fin (n - 2), (a_sh j - 1)) + b - 1)).symm
    (Fin.cast (concTgtDims_v hn3 a_sh b) x) <;> rfl

private def concCoeffIso (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (b : ℕ) :
    (∀ d : Fin n, Fin (concTgtDims hn3 a_sh b d)) → K :=
  let u : Fin n := ⟨n - 2, by omega⟩
  let v : Fin n := ⟨n - 1, by omega⟩
  let S_deg : ℕ := ∑ j : Fin (n - 2), (a_sh j - 1)
  let d_in : ℕ := b - 1
  let d_out : ℕ := S_deg + b - 1
  fun idx =>
    let t_sh : ℕ := ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1
    let u_sum := (finSumFinEquiv (m := d_in + 2) (n := d_in)).symm
      (Fin.cast (concTgtDims_u hn3 a_sh b) (idx u))
    let v_sum := (finSumFinEquiv (m := d_out + 2) (n := d_out)).symm
      (Fin.cast (concTgtDims_v hn3 a_sh b) (idx v))
    match u_sum, v_sum with
    | .inl i, .inl r => if r.1 = i.1 + t_sh then 1 else 0
    | .inr _, .inl _ => 0
    | .inr j, .inr r => if r.1 = j.1 + t_sh then 1 else 0
    | .inl i, .inr r =>
      if i.1 = d_in + 1 ∧ d_in + t_sh < d_out ∧ r.1 = d_in + t_sh then 1 else 0

private def concATgt (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (b : ℕ) : TensorObj K n :=
  { V := fun d => Fin (concTgtDims hn3 a_sh b d) → K
    t := ∑ idx : (∀ d : Fin n, Fin (concTgtDims hn3 a_sh b d)),
      if ∑ d : Fin n, concW hn3 a_sh b d (idx d) = 0 then
        concCoeffIso K hn3 a_sh b idx •
          tprod K (fun d => (Pi.single (idx d) (1 : K) : Fin (concTgtDims hn3 a_sh b d) → K))
      else 0 }

private def concTIso (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (b : ℕ) : TensorObj K n :=
  { V := fun d => Fin (concTgtDims hn3 a_sh b d) → K
    t := ∑ idx : (∀ d : Fin n, Fin (concTgtDims hn3 a_sh b d)),
      concCoeffIso K hn3 a_sh b idx •
        tprod K (fun d => (Pi.single (idx d) (1 : K) : Fin (concTgtDims hn3 a_sh b d) → K)) }

private lemma conc_deg_tgt_iso (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (b : ℕ) :
    Degenerates (concATgt K hn3 a_sh b) (concTIso K hn3 a_sh b) := by
  let u : Fin n := ⟨n - 2, by omega⟩
  let v : Fin n := ⟨n - 1, by omega⟩
  have huv : u ≠ v := fun h => by have := congrArg Fin.val h; dsimp [u, v] at this; omega
  have hmin : ∀ idx : (∀ d : Fin n, Fin (concTgtDims hn3 a_sh b d)),
      concCoeffIso K hn3 a_sh b idx ≠ 0 → (0 : ℤ) ≤ ∑ d : Fin n, concW hn3 a_sh b d (idx d) := by
    intro idx hnz
    have hsum_w : ∑ d : Fin n, concW hn3 a_sh b d (idx d) =
        concW hn3 a_sh b u (idx u) + concW hn3 a_sh b v (idx v) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
        ← Finset.add_sum_erase (Finset.univ.erase u) _
          (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
      have hrest : ∑ d ∈ (Finset.univ.erase u).erase v, concW hn3 a_sh b d (idx d) = 0 :=
        Finset.sum_eq_zero fun d hd => by
          have hdv' : d ≠ v := Finset.ne_of_mem_erase hd
          have hdu' : d ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hd)
          exact concW_ne hn3 a_sh b hdu' hdv' (idx d)
      rw [hrest, add_zero]
    rw [hsum_w, concW_u, concW_v]
    dsimp only [concCoeffIso] at hnz
    rcases hu_s : (finSumFinEquiv (m := (b - 1) + 2) (n := b - 1)).symm
        (Fin.cast (concTgtDims_u hn3 a_sh b) (idx ⟨n - 2, by omega⟩)) with i | j <;>
      rcases hv_s : (finSumFinEquiv (m := ((∑ j : Fin (n - 2), (a_sh j - 1)) + b - 1) + 2)
          (n := (∑ j : Fin (n - 2), (a_sh j - 1)) + b - 1)).symm
          (Fin.cast (concTgtDims_v hn3 a_sh b) (idx ⟨n - 1, by omega⟩)) with r | r
    · simp
    · simp
    · simp only [hu_s, hv_s] at hnz; exact absurd rfl hnz
    · simp
  exact degenerates_of_weights (concCoeffIso K hn3 a_sh b) (concW hn3 a_sh b) hmin

private lemma conc_deg_iso_src (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) {b : ℕ} (hb : 2 ≤ b) :
    let u : Fin n := ⟨n - 2, by omega⟩
    let v : Fin n := ⟨n - 1, by omega⟩
    Degenerates (concTIso K hn3 a_sh b)
      (TensorObj.kron (polyMulTensor K n (concExtendLast a_sh b)) (edgeTensor K u v 2)) := by
  intro u v
  let extendLast := concExtendLast a_sh
  have huv : u ≠ v := fun h => by
    have := congrArg Fin.val h; dsimp [u, v] at this; omega
  set S_deg : ℕ := ∑ j : Fin (n - 2), (a_sh j - 1)
  have hout_x : ∀ x : ℕ, 0 < x → 1 + ∑ j : Fin (n - 1), (extendLast x j - 1) = S_deg + x := by
    intro x hx
    dsimp [extendLast, concExtendLast, S_deg]
    have hn1 : (n - 2) + 1 = n - 1 := by omega
    let e : Fin ((n - 2) + 1) ≃ Fin (n - 1) := finCongr hn1
    rw [← e.sum_comp, Fin.sum_univ_castSucc]
    have h1 : ∑ j : Fin (n - 2),
        ((if hj : (e j.castSucc).1 < n - 2 then a_sh ⟨(e j.castSucc).1, hj⟩ else x) - 1) =
        ∑ j : Fin (n - 2), (a_sh j - 1) :=
      Finset.sum_congr rfl fun j _ => by simp [e, j.2]
    have h2 : (if hj : (e (Fin.last (n - 2))).1 < n - 2 then
        a_sh ⟨(e (Fin.last (n - 2))).1, hj⟩ else x) - 1 = x - 1 := by simp [e]
    rw [h1, h2]; omega
  set d_in : ℕ := b - 1
  set d_out : ℕ := S_deg + b - 1
  have hdim_u_C : polyDims (extendLast b) u = d_in + 1 := by
    have hu1 : u.1 < n - 1 := by dsimp [u]; omega
    have hu2 : ¬ u.1 < n - 2 := by dsimp [u]; omega
    dsimp [polyDims, extendLast, concExtendLast]; rw [dif_pos hu1, dif_neg hu2]; dsimp [d_in]; omega
  have hdim_v_C : polyDims (extendLast b) v = d_out + 1 := by
    have hv1 : ¬ v.1 < n - 1 := by dsimp [v]; omega
    dsimp [polyDims]; rw [dif_neg hv1, hout_x b (by omega)]; dsimp [d_out]; omega
  have hdim_sh_C : ∀ (d : Fin n) (hdu : d ≠ u) (hdv : d ≠ v),
      polyDims (extendLast b) d = a_sh ⟨d.1, by
        have := d.2; have h1 : d.1 ≠ n - 2 := fun h => hdu (Fin.ext h)
        have h2 : d.1 ≠ n - 1 := fun h => hdv (Fin.ext h); omega⟩ := by
    intro d hdu hdv
    have hlt2 : d.1 < n - 2 := by
      have := d.2; have h1 : d.1 ≠ n - 2 := fun h => hdu (Fin.ext h)
      have h2 : d.1 ≠ n - 1 := fun h => hdv (Fin.ext h); omega
    have hlt1 : d.1 < n - 1 := by omega
    dsimp [polyDims, extendLast, concExtendLast]; rw [dif_pos hlt1, dif_pos hlt2]
  let tgtDims := concTgtDims hn3 a_sh b
  have hdim_u_tgt : tgtDims u = (d_in + 2) + d_in := concTgtDims_u hn3 a_sh b
  have hdim_v_tgt : tgtDims v = (d_out + 2) + d_out := concTgtDims_v hn3 a_sh b
  let coeffIso := concCoeffIso K hn3 a_sh b
  let V : Fin n → Type u := fun d => Fin (tgtDims d) → K
  let T_iso := concTIso K hn3 a_sh b
  let T_src := TensorObj.kron (polyMulTensor K n (extendLast b)) (edgeTensor K u v 2)
  let L_u : T_src.V u →ₗ[K] T_iso.V u :=
    TensorProduct.lift
      { toFun := fun g₁ =>
          { toFun := fun g₂ col =>
              ∑ p : Fin (d_in + 1) × Fin 2,
                g₁ (Fin.cast hdim_u_C.symm p.1) * g₂ (edgeLab' u v p.2 u) *
                  bsMat K d_in (finProdFinEquiv p) (Fin.cast hdim_u_tgt col)
            map_add' := fun x y => by
              funext col
              change ∑ p : Fin (d_in + 1) × Fin 2,
                  g₁ (Fin.cast hdim_u_C.symm p.1) * (x (edgeLab' u v p.2 u) + y (edgeLab' u v p.2 u)) *
                    bsMat K d_in (finProdFinEquiv p) (Fin.cast hdim_u_tgt col) =
                (∑ p : Fin (d_in + 1) × Fin 2,
                  g₁ (Fin.cast hdim_u_C.symm p.1) * x (edgeLab' u v p.2 u) *
                    bsMat K d_in (finProdFinEquiv p) (Fin.cast hdim_u_tgt col)) +
                (∑ p : Fin (d_in + 1) × Fin 2,
                  g₁ (Fin.cast hdim_u_C.symm p.1) * y (edgeLab' u v p.2 u) *
                    bsMat K d_in (finProdFinEquiv p) (Fin.cast hdim_u_tgt col))
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun p _ => by ring
            map_smul' := fun c x => by
              funext col
              change ∑ p : Fin (d_in + 1) × Fin 2,
                  g₁ (Fin.cast hdim_u_C.symm p.1) * (c * x (edgeLab' u v p.2 u)) *
                    bsMat K d_in (finProdFinEquiv p) (Fin.cast hdim_u_tgt col) =
                c * ∑ p : Fin (d_in + 1) × Fin 2,
                  g₁ (Fin.cast hdim_u_C.symm p.1) * x (edgeLab' u v p.2 u) *
                    bsMat K d_in (finProdFinEquiv p) (Fin.cast hdim_u_tgt col)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ => by ring }
        map_add' := fun x y => by
          apply LinearMap.ext; intro g₂; funext col
          change ∑ p : Fin (d_in + 1) × Fin 2,
              (x (Fin.cast hdim_u_C.symm p.1) + y (Fin.cast hdim_u_C.symm p.1)) * g₂ (edgeLab' u v p.2 u) *
                bsMat K d_in (finProdFinEquiv p) (Fin.cast hdim_u_tgt col) =
            (∑ p : Fin (d_in + 1) × Fin 2,
              x (Fin.cast hdim_u_C.symm p.1) * g₂ (edgeLab' u v p.2 u) *
                bsMat K d_in (finProdFinEquiv p) (Fin.cast hdim_u_tgt col)) +
            (∑ p : Fin (d_in + 1) × Fin 2,
              y (Fin.cast hdim_u_C.symm p.1) * g₂ (edgeLab' u v p.2 u) *
                bsMat K d_in (finProdFinEquiv p) (Fin.cast hdim_u_tgt col))
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => by ring
        map_smul' := fun c x => by
          apply LinearMap.ext; intro g₂; funext col
          change ∑ p : Fin (d_in + 1) × Fin 2,
              (c * x (Fin.cast hdim_u_C.symm p.1)) * g₂ (edgeLab' u v p.2 u) *
                bsMat K d_in (finProdFinEquiv p) (Fin.cast hdim_u_tgt col) =
            c * ∑ p : Fin (d_in + 1) × Fin 2,
              x (Fin.cast hdim_u_C.symm p.1) * g₂ (edgeLab' u v p.2 u) *
                bsMat K d_in (finProdFinEquiv p) (Fin.cast hdim_u_tgt col)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring }
  let L_v : T_src.V v →ₗ[K] T_iso.V v :=
    TensorProduct.lift
      { toFun := fun g₁ =>
          { toFun := fun g₂ col =>
              ∑ p : Fin (d_out + 1) × Fin 2,
                g₁ (Fin.cast hdim_v_C.symm p.1) * g₂ (edgeLab' u v p.2 v) *
                  bsInvMat K d_out (Fin.cast hdim_v_tgt col) (finProdFinEquiv p)
            map_add' := fun x y => by
              funext col
              change ∑ p : Fin (d_out + 1) × Fin 2,
                  g₁ (Fin.cast hdim_v_C.symm p.1) * (x (edgeLab' u v p.2 v) + y (edgeLab' u v p.2 v)) *
                    bsInvMat K d_out (Fin.cast hdim_v_tgt col) (finProdFinEquiv p) =
                (∑ p : Fin (d_out + 1) × Fin 2,
                  g₁ (Fin.cast hdim_v_C.symm p.1) * x (edgeLab' u v p.2 v) *
                    bsInvMat K d_out (Fin.cast hdim_v_tgt col) (finProdFinEquiv p)) +
                (∑ p : Fin (d_out + 1) × Fin 2,
                  g₁ (Fin.cast hdim_v_C.symm p.1) * y (edgeLab' u v p.2 v) *
                    bsInvMat K d_out (Fin.cast hdim_v_tgt col) (finProdFinEquiv p))
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun p _ => by ring
            map_smul' := fun c x => by
              funext col
              change ∑ p : Fin (d_out + 1) × Fin 2,
                  g₁ (Fin.cast hdim_v_C.symm p.1) * (c * x (edgeLab' u v p.2 v)) *
                    bsInvMat K d_out (Fin.cast hdim_v_tgt col) (finProdFinEquiv p) =
                c * ∑ p : Fin (d_out + 1) × Fin 2,
                  g₁ (Fin.cast hdim_v_C.symm p.1) * x (edgeLab' u v p.2 v) *
                    bsInvMat K d_out (Fin.cast hdim_v_tgt col) (finProdFinEquiv p)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ => by ring }
        map_add' := fun x y => by
          apply LinearMap.ext; intro g₂; funext col
          change ∑ p : Fin (d_out + 1) × Fin 2,
              (x (Fin.cast hdim_v_C.symm p.1) + y (Fin.cast hdim_v_C.symm p.1)) * g₂ (edgeLab' u v p.2 v) *
                bsInvMat K d_out (Fin.cast hdim_v_tgt col) (finProdFinEquiv p) =
            (∑ p : Fin (d_out + 1) × Fin 2,
              x (Fin.cast hdim_v_C.symm p.1) * g₂ (edgeLab' u v p.2 v) *
                bsInvMat K d_out (Fin.cast hdim_v_tgt col) (finProdFinEquiv p)) +
            (∑ p : Fin (d_out + 1) × Fin 2,
              y (Fin.cast hdim_v_C.symm p.1) * g₂ (edgeLab' u v p.2 v) *
                bsInvMat K d_out (Fin.cast hdim_v_tgt col) (finProdFinEquiv p))
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => by ring
        map_smul' := fun c x => by
          apply LinearMap.ext; intro g₂; funext col
          change ∑ p : Fin (d_out + 1) × Fin 2,
              (c * x (Fin.cast hdim_v_C.symm p.1)) * g₂ (edgeLab' u v p.2 v) *
                bsInvMat K d_out (Fin.cast hdim_v_tgt col) (finProdFinEquiv p) =
            c * ∑ p : Fin (d_out + 1) × Fin 2,
              x (Fin.cast hdim_v_C.symm p.1) * g₂ (edgeLab' u v p.2 v) *
                bsInvMat K d_out (Fin.cast hdim_v_tgt col) (finProdFinEquiv p)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring }
  let L_sh : ∀ d : Fin n, d ≠ u → d ≠ v → T_src.V d →ₗ[K] T_iso.V d := fun d hdu hdv =>
    have hlt2 : d.1 < n - 2 := by
      have := d.2; have h1 : d.1 ≠ n - 2 := fun h => hdu (Fin.ext h)
      have h2 : d.1 ≠ n - 1 := fun h => hdv (Fin.ext h); omega
    have hdim_d : tgtDims d = polyDims (extendLast b) d := by
      dsimp only [tgtDims, concTgtDims]; rw [dif_pos hlt2, hdim_sh_C d hdu hdv]
    TensorProduct.lift
      { toFun := fun g₁ =>
          { toFun := fun g₂ col => g₁ (Fin.cast hdim_d col) * g₂ (edgeLab' u v 0 d)
            map_add' := fun x y => by
              funext col; change g₁ (Fin.cast hdim_d col) * (x _ + y _) = _ + _; ring
            map_smul' := fun c x => by
              funext col; change g₁ (Fin.cast hdim_d col) * (c * x _) = c * (_ * _); ring }
        map_add' := fun x y => by
          apply LinearMap.ext; intro g₂; funext col
          dsimp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
          change (x (Fin.cast hdim_d col) + y (Fin.cast hdim_d col)) * g₂ (edgeLab' u v 0 d) =
            x (Fin.cast hdim_d col) * g₂ (edgeLab' u v 0 d) +
            y (Fin.cast hdim_d col) * g₂ (edgeLab' u v 0 d)
          ring
        map_smul' := fun c x => by
          apply LinearMap.ext; intro g₂; funext col
          dsimp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk]
          change (c * x (Fin.cast hdim_d col)) * g₂ (edgeLab' u v 0 d) =
            c * (x (Fin.cast hdim_d col) * g₂ (edgeLab' u v 0 d))
          ring }
  let L : ∀ d : Fin n, T_src.V d →ₗ[K] T_iso.V d := fun d =>
    if hdu : d = u then hdu ▸ L_u
    else if hdv : d = v then hdv ▸ L_v
    else L_sh d hdu hdv
  have hT_iso_eq : PiTensorProduct.map L T_src.t = T_iso.t := by
    change PiTensorProduct.map L T_src.t = ∑ idx : (∀ d : Fin n, Fin (tgtDims d)),
      coeffIso idx • tprod K (fun d => (Pi.single (idx d) (1 : K) : V d))
    let C_b := polyMulTensor K n (extendLast b)
    have hE_t : (edgeTensor K u v 2).t = ∑ α : Fin 2, tprod K (eEdge' (K := K) u v α) :=
      edgeTensor_t_eq' u v huv
    have hinter : ∀ (i : (j : Fin (n - 1)) → Fin (extendLast b j)) (α : Fin 2),
        interchange (tprod K (s := C_b.V) fun d => (Pi.single (polyIdx (extendLast b) i d) (1 : K) : C_b.V d))
          (tprod K (eEdge' (K := K) u v α)) =
        tprod K (s := T_src.V) fun d => (Pi.single (polyIdx (extendLast b) i d) (1 : K) : C_b.V d) ⊗ₜ[K]
          eEdge' (K := K) u v α d := fun i α => by
      erw [interchange_tprod']; rfl
    have hsrc_t : T_src.t = ∑ i : ((j : Fin (n - 1)) → Fin (extendLast b j)), ∑ α : Fin 2,
        tprod K (s := T_src.V) (fun d => (Pi.single (polyIdx (extendLast b) i d) (1 : K) : C_b.V d) ⊗ₜ[K]
          eEdge' (K := K) u v α d) := by
      change interchange
          (∑ i : ((j : Fin (n - 1)) → Fin (extendLast b j)),
            tprod K (s := C_b.V) (fun d => (Pi.single (polyIdx (extendLast b) i d) (1 : K) : C_b.V d)))
          (edgeTensor K u v 2).t = _
      conv_lhs => arg 1; rw [map_sum]
      rw [hE_t, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun α _ => hinter i α
    have hmap_src : ∀ (i : (j : Fin (n - 1)) → Fin (extendLast b j)) (α : Fin 2),
        PiTensorProduct.map L (tprod K (s := T_src.V) (fun d =>
          (Pi.single (polyIdx (extendLast b) i d) (1 : K) : C_b.V d) ⊗ₜ[K]
            eEdge' (K := K) u v α d)) =
        tprod K (fun d => L d ((Pi.single (polyIdx (extendLast b) i d) (1 : K) : C_b.V d) ⊗ₜ[K]
          eEdge' (K := K) u v α d)) := fun i α => by
      erw [PiTensorProduct.map_tprod]
    rw [hsrc_t, map_sum]
    simp_rw [map_sum, hmap_src]
    let eIdx : (((j : Fin (n - 2)) → Fin (a_sh j)) × Fin (d_in + 1)) ≃
        ((j : Fin (n - 1)) → Fin (extendLast b j)) :=
      { toFun := fun ⟨i_sh, i_u⟩ j =>
          if hj : j.1 < n - 2 then Fin.cast (by dsimp [extendLast, concExtendLast]; rw [dif_pos hj]) (i_sh ⟨j.1, hj⟩)
          else Fin.cast (by dsimp [extendLast, concExtendLast]; rw [dif_neg hj]; dsimp [d_in]; omega) i_u
        invFun := fun i =>
          (fun j => Fin.cast (by simp only [extendLast, concExtendLast, dif_pos j.2]) (i ⟨j.1, by omega⟩),
           Fin.cast (by
             have hnot : ¬ (n - 2) < n - 2 := lt_irrefl _
             dsimp [extendLast, concExtendLast]; rw [dif_neg hnot]; dsimp [d_in]; omega) (i ⟨n - 2, by omega⟩))
        left_inv := fun ⟨i_sh, i_u⟩ =>
          Prod.ext (funext fun j => Fin.ext (by simp [j.2])) (Fin.ext (by simp))
        right_inv := fun i => by
          funext j; ext
          by_cases hj : j.1 < n - 2
          · simp [hj]
          · have hval_j : j.1 = n - 2 := by have := j.2; omega
            have hj_eq : j = ⟨n - 2, by omega⟩ := Fin.ext hval_j
            simp only [dif_neg hj, Fin.val_cast]
            exact congrArg (fun k => (i k).1) hj_eq.symm }
    rw [← eIdx.sum_comp]
    rw [Fintype.sum_prod_type]
    let L_term : ∀ (i_sh : (j : Fin (n - 2)) → Fin (a_sh j)) (i_u : Fin (d_in + 1)) (α : Fin 2),
        PiTensorProduct K V := fun i_sh i_u α =>
      let t_sh : ℕ := ∑ j : Fin (n - 2), (i_sh j).1
      have ht_sh_le : t_sh ≤ S_deg := by
        dsimp [t_sh]
        refine Finset.sum_le_sum fun j _ => Nat.le_sub_one_of_lt (i_sh j).2
      let f_base : ∀ d : Fin n, V d := fun d =>
        if hd : d.1 < n - 2 then Pi.single (Fin.cast (by dsimp [tgtDims, concTgtDims]; rw [dif_pos hd]) (i_sh ⟨d.1, hd⟩)) (1 : K)
        else if hdu : d = u then
          fun col => bsMat K d_in (finProdFinEquiv (i_u, α)) (Fin.cast (hdu ▸ hdim_u_tgt) col)
        else
          fun col => bsInvMat K d_out (Fin.cast (by
            have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h => hdu (Fin.ext h); dsimp [v]; omega)
            exact hdv ▸ hdim_v_tgt) col) (finProdFinEquiv (⟨i_u.1 + t_sh, by
              have hle := ht_sh_le; have := i_u.2; dsimp [d_out, d_in] at hle this ⊢; omega⟩, α))
      tprod K f_base
    have hL_match : ∀ (i_sh : (j : Fin (n - 2)) → Fin (a_sh j)) (i_u : Fin (d_in + 1)) (α : Fin 2),
        tprod K (fun d => L d ((Pi.single (polyIdx (extendLast b) (eIdx (i_sh, i_u)) d) (1 : K) : C_b.V d) ⊗ₜ[K]
          eEdge' (K := K) u v α d)) = L_term i_sh i_u α := fun i_sh i_u α => by
      dsimp only [L_term]
      congr 1; funext d
      have ht_sh_eq : ∑ j : Fin (n - 1), (eIdx (i_sh, i_u) j).1 =
          i_u.1 + ∑ j : Fin (n - 2), (i_sh j).1 := by
        have hn1 : (n - 2) + 1 = n - 1 := by omega
        let e : Fin ((n - 2) + 1) ≃ Fin (n - 1) := finCongr hn1
        rw [← e.sum_comp, Fin.sum_univ_castSucc, add_comm]
        congr 1
        · simp only [e, eIdx, Equiv.coe_fn_mk, finCongr_apply, Fin.val_cast, Fin.val_last,
            lt_self_iff_false, ↓reduceDIte]
        · refine Finset.sum_congr rfl fun j _ => ?_
          simp only [e, eIdx, Equiv.coe_fn_mk, finCongr_apply, Fin.val_cast, Fin.val_castSucc,
            j.2, ↓reduceDIte]
          exact congrArg (fun k => (i_sh k).1) (Fin.ext (by simp [finCongr_apply]))
      have ht_sh_le : ∑ j : Fin (n - 2), (i_sh j).1 ≤ S_deg :=
        Finset.sum_le_sum fun j _ => Nat.le_sub_one_of_lt (i_sh j).2
      by_cases hd2 : d.1 < n - 2
      · have hdu : d ≠ u := fun h => by have := congrArg Fin.val h; dsimp [u] at this; omega
        have hdv : d ≠ v := fun h => by have := congrArg Fin.val h; dsimp [v] at this; omega
        have hLd : L d = L_sh d hdu hdv := by dsimp only [L]; rw [dif_neg hdu, dif_neg hdv]
        have hR : (if hd : d.1 < n - 2 then Pi.single (Fin.cast (by dsimp [tgtDims, concTgtDims]; rw [dif_pos hd]) (i_sh ⟨d.1, hd⟩)) (1 : K)
            else if hdu : d = u then fun col => bsMat K d_in (finProdFinEquiv (i_u, α)) (Fin.cast (hdu ▸ hdim_u_tgt) col)
            else fun col => bsInvMat K d_out (Fin.cast (by
              have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h => hdu (Fin.ext h); dsimp [v]; omega)
              exact hdv ▸ hdim_v_tgt) col) (finProdFinEquiv (⟨i_u.1 + ∑ j : Fin (n - 2), (i_sh j).1, by
                have hle := ht_sh_le; have := i_u.2; dsimp [d_out, d_in] at hle this ⊢; omega⟩, α))) =
            Pi.single (Fin.cast (by dsimp [tgtDims, concTgtDims]; rw [dif_pos hd2]) (i_sh ⟨d.1, hd2⟩)) (1 : K) :=
          dif_pos hd2
        rw [hLd, hR]
        erw [TensorProduct.lift.tmul]
        funext col
        have hdim_d : tgtDims d = polyDims (extendLast b) d := by
          dsimp only [tgtDims, concTgtDims]; rw [dif_pos hd2, hdim_sh_C d hdu hdv]
        change (Pi.single (polyIdx (extendLast b) (eIdx (i_sh, i_u)) d) (1 : K) : C_b.V d)
            (Fin.cast hdim_d col) * eEdge' (K := K) u v α d (edgeLab' u v 0 d) =
          (Pi.single (Fin.cast (by dsimp [tgtDims, concTgtDims]; rw [dif_pos hd2] : tgtDims d = a_sh ⟨d.1, hd2⟩).symm
            (i_sh ⟨d.1, hd2⟩)) (1 : K) : V d) col
        have hE1 : eEdge' (K := K) u v α d (edgeLab' u v 0 d) = 1 := by
          change (Pi.single (edgeLab' u v α d) (1 : K) :
              ((j : Fin n) → Fin (edgeDim u v 2 d j)) → K) (edgeLab' u v 0 d) = 1
          have hlab_eq : edgeLab' u v 0 d = edgeLab' u v α d := by
            funext j; ext
            have hdim1 : edgeDim u v 2 d j = 1 := by simp [edgeDim, hdu, hdv]
            have hA := (edgeLab' u v (0 : Fin 2) d j).2; have hB := (edgeLab' u v α d j).2; omega
          rw [hlab_eq, Pi.single_eq_same]
        rw [hE1, mul_one, Pi.single_apply, Pi.single_apply]
        have hiff : (Fin.cast (by dsimp [tgtDims, concTgtDims]; rw [dif_pos hd2, hdim_sh_C d hdu hdv] :
              tgtDims d = polyDims (extendLast b) d) col) =
            polyIdx (extendLast b) (eIdx (i_sh, i_u)) d ↔
            col = Fin.cast (by dsimp [tgtDims, concTgtDims]; rw [dif_pos hd2] : a_sh ⟨d.1, hd2⟩ = tgtDims d)
              (i_sh ⟨d.1, hd2⟩) := by
          constructor <;> intro h <;> ext
          · have hv := congrArg Fin.val h
            simp only [Fin.val_cast, polyIdx, dif_pos (by omega : d.1 < n - 1),
              eIdx, Equiv.coe_fn_mk, dif_pos hd2] at hv
            exact hv
          · have hv := congrArg Fin.val h
            simp only [Fin.val_cast, polyIdx, dif_pos (by omega : d.1 < n - 1),
              eIdx, Equiv.coe_fn_mk, dif_pos hd2]
            exact hv
        exact if_congr hiff rfl rfl
      · rw [dif_neg hd2]
        by_cases hdu : d = u
        · subst hdu
          dsimp only [L]
          rw [dif_pos rfl, dif_pos rfl]
          erw [TensorProduct.lift.tmul]
          funext col
          change (∑ p : Fin (d_in + 1) × Fin 2,
            (Pi.single (polyIdx (extendLast b) (eIdx (i_sh, i_u)) u) (1 : K) : C_b.V u)
              (Fin.cast hdim_u_C.symm p.1) *
            eEdge' (K := K) u v α u (edgeLab' u v p.2 u) *
            bsMat K d_in (finProdFinEquiv p) (Fin.cast hdim_u_tgt col)) =
            bsMat K d_in (finProdFinEquiv (i_u, α)) (Fin.cast hdim_u_tgt col)
          have hiu : Fin.cast hdim_u_C.symm i_u = polyIdx (extendLast b) (eIdx (i_sh, i_u)) u := by
            ext; dsimp [polyIdx, eIdx]; rw [dif_pos (by dsimp [u]; omega), dif_neg (by dsimp [u]; omega)]; rfl
          have hp_u : Fin.cast hdim_u_C (polyIdx (extendLast b) (eIdx (i_sh, i_u)) u) = i_u := by
            rw [← hiu, Fin.cast_cast, Fin.cast_eq_self]
          rw [Finset.sum_eq_single (i_u, α)]
          · have h1 : (Pi.single (polyIdx (extendLast b) (eIdx (i_sh, i_u)) u) (1 : K) : C_b.V u)
                (Fin.cast hdim_u_C.symm i_u) = 1 := by
              rw [hiu, Pi.single_eq_same]
            have h2 : eEdge' (K := K) u v α u (edgeLab' u v α u) = 1 := by
              change (Pi.single (edgeLab' u v α u) (1 : K) :
                  ((j : Fin n) → Fin (edgeDim u v 2 u j)) → K) (edgeLab' u v α u) = 1
              rw [Pi.single_eq_same]
            rw [h1, h2, mul_one, one_mul]
          · intro p _ hpne
            by_cases hp1 : p.1 = i_u
            · have hp2 : p.2 ≠ α := fun h => hpne (Prod.ext hp1 h)
              have h2 : eEdge' (K := K) u v α u (edgeLab' u v p.2 u) = 0 := by
                change (Pi.single (edgeLab' u v α u) (1 : K) :
                    ((j : Fin n) → Fin (edgeDim u v 2 u j)) → K) (edgeLab' u v p.2 u) = 0
                rw [Pi.single_eq_of_ne]
                intro h
                have hv := congrArg Fin.val (congrFun h v)
                dsimp [edgeLab'] at hv; rw [dif_pos ⟨rfl, rfl⟩, dif_pos ⟨rfl, rfl⟩] at hv
                exact hp2 (Fin.ext hv)
              rw [h2, mul_zero, zero_mul]
            · have h1 : (Pi.single (polyIdx (extendLast b) (eIdx (i_sh, i_u)) u) (1 : K) : C_b.V u)
                  (Fin.cast hdim_u_C.symm p.1) = 0 := by
                rw [Pi.single_eq_of_ne]
                intro h
                have hv := congrArg Fin.val h
                have hpu := congrArg Fin.val hp_u
                simp only [Fin.val_cast] at hv hpu
                exact hp1 (Fin.ext (hv.trans hpu))
              rw [h1, zero_mul, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h => hdu (Fin.ext h); dsimp [v]; omega)
          subst hdv
          have hLv : L v = L_v := by dsimp only [L]; rw [dif_neg huv.symm, dif_pos rfl]
          rw [hLv, dif_neg huv.symm]
          erw [TensorProduct.lift.tmul]
          funext col
          change (∑ p : Fin (d_out + 1) × Fin 2,
            (Pi.single (polyIdx (extendLast b) (eIdx (i_sh, i_u)) v) (1 : K) : C_b.V v)
              (Fin.cast hdim_v_C.symm p.1) *
            eEdge' (K := K) u v α v (edgeLab' u v p.2 v) *
            bsInvMat K d_out (Fin.cast hdim_v_tgt col) (finProdFinEquiv p)) =
            bsInvMat K d_out (Fin.cast hdim_v_tgt col)
              (finProdFinEquiv (⟨i_u.1 + ∑ j : Fin (n - 2), (i_sh j).1, by
                have hle := ht_sh_le; have := i_u.2; dsimp [d_out, d_in] at hle this ⊢; omega⟩, α))
          let i_v : Fin (d_out + 1) := ⟨i_u.1 + ∑ j : Fin (n - 2), (i_sh j).1, by
            have hle := ht_sh_le; have := i_u.2; dsimp [d_out, d_in] at hle this ⊢; omega⟩
          have hiv : Fin.cast hdim_v_C.symm i_v = polyIdx (extendLast b) (eIdx (i_sh, i_u)) v := by
            ext; dsimp [polyIdx, i_v]; rw [dif_neg (by dsimp [v]; omega), ht_sh_eq]
          have hp_v : Fin.cast hdim_v_C (polyIdx (extendLast b) (eIdx (i_sh, i_u)) v) = i_v := by
            rw [← hiv, Fin.cast_cast, Fin.cast_eq_self]
          rw [Finset.sum_eq_single (i_v, α)]
          · have h1 : (Pi.single (polyIdx (extendLast b) (eIdx (i_sh, i_u)) v) (1 : K) : C_b.V v)
                (Fin.cast hdim_v_C.symm i_v) = 1 := by
              rw [hiv, Pi.single_eq_same]
            have h2 : eEdge' (K := K) u v α v (edgeLab' u v α v) = 1 := by
              change (Pi.single (edgeLab' u v α v) (1 : K) :
                  ((j : Fin n) → Fin (edgeDim u v 2 v j)) → K) (edgeLab' u v α v) = 1
              rw [Pi.single_eq_same]
            rw [h1, h2, mul_one, one_mul]
          · intro p _ hpne
            by_cases hp1 : p.1 = i_v
            · have hp2 : p.2 ≠ α := fun h => hpne (Prod.ext hp1 h)
              have h2 : eEdge' (K := K) u v α v (edgeLab' u v p.2 v) = 0 := by
                change (Pi.single (edgeLab' u v α v) (1 : K) :
                    ((j : Fin n) → Fin (edgeDim u v 2 v j)) → K) (edgeLab' u v p.2 v) = 0
                rw [Pi.single_eq_of_ne]
                intro h
                have hv := congrArg Fin.val (congrFun h u)
                simp only [edgeLab', huv.symm, false_and, ↓reduceDIte, and_self, Fin.val_cast] at hv
                exact hp2 (Fin.ext hv)
              rw [h2, mul_zero, zero_mul]
            · have h1 : (Pi.single (polyIdx (extendLast b) (eIdx (i_sh, i_u)) v) (1 : K) : C_b.V v)
                  (Fin.cast hdim_v_C.symm p.1) = 0 := by
                rw [Pi.single_eq_of_ne]
                intro h
                have hv := congrArg Fin.val h
                have hpv := congrArg Fin.val hp_v
                simp only [Fin.val_cast] at hv hpv
                exact hp1 (Fin.ext (hv.trans hpv))
              rw [h1, zero_mul, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hL_match]
    have ht_sh_le' : ∀ i_sh : (j : Fin (n - 2)) → Fin (a_sh j),
        ∑ j : Fin (n - 2), (i_sh j).1 ≤ S_deg := fun i_sh =>
      Finset.sum_le_sum fun j _ => Nat.le_sub_one_of_lt (i_sh j).2
    let expandUV : ∀ (i_sh : (j : Fin (n - 2)) → Fin (a_sh j)) (col_u : Fin (tgtDims u))
        (col_v : Fin (tgtDims v)), (∀ d : Fin n, Fin (tgtDims d)) := fun i_sh col_u col_v d =>
      if hd : d.1 < n - 2 then Fin.cast (by dsimp [tgtDims, concTgtDims]; rw [dif_pos hd]) (i_sh ⟨d.1, hd⟩)
      else if hdu : d = u then Fin.cast (by subst hdu; rfl) col_u
      else Fin.cast (by
        have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h => hdu (Fin.ext h); dsimp [v]; omega)
        subst hdv; exact rfl) col_v
    have hL_exp : ∀ (i_sh : (j : Fin (n - 2)) → Fin (a_sh j)) (i_u : Fin (d_in + 1)) (α : Fin 2),
        L_term i_sh i_u α = ∑ col_u : Fin (tgtDims u), ∑ col_v : Fin (tgtDims v),
          (bsMat K d_in (finProdFinEquiv (i_u, α)) (Fin.cast hdim_u_tgt col_u) *
           bsInvMat K d_out (Fin.cast hdim_v_tgt col_v)
            (finProdFinEquiv (⟨i_u.1 + ∑ j : Fin (n - 2), (i_sh j).1, by
              have hle := ht_sh_le' i_sh; have := i_u.2; dsimp [d_out, d_in] at hle this ⊢; omega⟩, α))) •
            tprod K (fun d => (Pi.single (expandUV i_sh col_u col_v d) (1 : K) : V d)) := by
      intro i_sh i_u α
      let t_sh := ∑ j : Fin (n - 2), (i_sh j).1
      have ht_le := ht_sh_le' i_sh
      let cU : Fin (tgtDims u) → K := fun col_u =>
        bsMat K d_in (finProdFinEquiv (i_u, α)) (Fin.cast hdim_u_tgt col_u)
      let cV : Fin (tgtDims v) → K := fun col_v =>
        bsInvMat K d_out (Fin.cast hdim_v_tgt col_v)
          (finProdFinEquiv (⟨i_u.1 + t_sh, by have := i_u.2; dsimp [d_out, d_in] at ht_le this ⊢; omega⟩, α))
      let f_base : ∀ d : Fin n, V d := fun d =>
        if hd : d.1 < n - 2 then Pi.single (Fin.cast (by dsimp [tgtDims, concTgtDims]; rw [dif_pos hd]) (i_sh ⟨d.1, hd⟩)) (1 : K)
        else if hdu : d = u then fun col => cU (Fin.cast (by subst hdu; rfl) col)
        else fun col => cV (Fin.cast (by
          have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h => hdu (Fin.ext h); dsimp [v]; omega)
          subst hdv; rfl) col)
      have hL_eq : L_term i_sh i_u α = tprod K f_base := rfl
      have hU_sum : f_base u = ∑ col_u : Fin (tgtDims u), cU col_u • (Pi.single col_u (1 : K) : V u) := by
        funext col
        dsimp only [f_base]
        rw [dif_neg (by dsimp [u]; omega), dif_pos rfl]
        simp [Finset.sum_apply, Pi.single_apply]
      have hV_sum : f_base v = ∑ col_v : Fin (tgtDims v), cV col_v • (Pi.single col_v (1 : K) : V v) := by
        funext col
        dsimp only [f_base]
        rw [dif_neg (by dsimp [v]; omega), dif_neg huv.symm]
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hL_eq]
      conv_lhs => rw [← Function.update_eq_self u f_base, hU_sum]
      rw [(PiTensorProduct.tprod K).map_update_sum]
      refine Finset.sum_congr rfl fun col_u _ => ?_
      rw [(PiTensorProduct.tprod K).map_update_smul]
      have hV_upd : Function.update f_base u (Pi.single col_u (1 : K) : V u) v =
          ∑ col_v : Fin (tgtDims v), cV col_v • (Pi.single col_v (1 : K) : V v) := by
        rw [Function.update_of_ne huv.symm, hV_sum]
      conv_lhs =>
        arg 2
        rw [← Function.update_eq_self v (Function.update f_base u (Pi.single col_u (1 : K) : V u)),
          hV_upd]
      rw [(PiTensorProduct.tprod K).map_update_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun col_v _ => ?_
      rw [(PiTensorProduct.tprod K).map_update_smul, smul_smul]
      have hf_eq : Function.update (Function.update f_base u (Pi.single col_u (1 : K) : V u))
          v (Pi.single col_v (1 : K) : V v) =
          fun d => (Pi.single (expandUV i_sh col_u col_v d) (1 : K) : V d) := by
        funext d
        by_cases hdv : d = v
        · subst hdv; simp [expandUV, huv.symm, show ¬ v.1 < n - 2 by dsimp [v]; omega]
        · rw [Function.update_of_ne hdv]
          by_cases hdu : d = u
          · subst hdu; simp [expandUV, show ¬ u.1 < n - 2 by dsimp [u]; omega]
          · rw [Function.update_of_ne hdu]
            have hd2 : d.1 < n - 2 := by
              have := d.2; have h1 : d.1 ≠ n - 2 := fun h => hdu (Fin.ext h)
              have h2 : d.1 ≠ n - 1 := fun h => hdv (Fin.ext h); omega
            dsimp only [f_base, expandUV]
            simp only [dif_pos hd2]
      rw [hf_eq]
    simp_rw [hL_exp]
    have hswap_all :
        (∑ i_sh : (j : Fin (n - 2)) → Fin (a_sh j), ∑ i_u : Fin (d_in + 1), ∑ α : Fin 2,
          ∑ col_u : Fin (tgtDims u), ∑ col_v : Fin (tgtDims v),
            (bsMat K d_in (finProdFinEquiv (i_u, α)) (Fin.cast hdim_u_tgt col_u) *
             bsInvMat K d_out (Fin.cast hdim_v_tgt col_v)
              (finProdFinEquiv (⟨i_u.1 + ∑ j : Fin (n - 2), (i_sh j).1, by
                have hle := ht_sh_le' i_sh; have := i_u.2; dsimp [d_out, d_in] at hle this ⊢; omega⟩, α))) •
              tprod K (fun d => (Pi.single (expandUV i_sh col_u col_v d) (1 : K) : V d))) =
        ∑ i_sh : (j : Fin (n - 2)) → Fin (a_sh j), ∑ col_u : Fin (tgtDims u), ∑ col_v : Fin (tgtDims v),
          (∑ i_u : Fin (d_in + 1), ∑ α : Fin 2,
            bsMat K d_in (finProdFinEquiv (i_u, α)) (Fin.cast hdim_u_tgt col_u) *
            bsInvMat K d_out (Fin.cast hdim_v_tgt col_v)
              (finProdFinEquiv (⟨i_u.1 + ∑ j : Fin (n - 2), (i_sh j).1, by
                have hle := ht_sh_le' i_sh; have := i_u.2; dsimp [d_out, d_in] at hle this ⊢; omega⟩, α))) •
            tprod K (fun d => (Pi.single (expandUV i_sh col_u col_v d) (1 : K) : V d)) := by
      refine Finset.sum_congr rfl fun i_sh _ => ?_
      simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin 2)) (t := Finset.univ (α := Fin (tgtDims u)))]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun col_u _ => ?_
      simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin 2)) (t := Finset.univ (α := Fin (tgtDims v)))]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun col_v _ => ?_
      simp_rw [Finset.sum_smul]
    trans (∑ i_sh : (j : Fin (n - 2)) → Fin (a_sh j), ∑ col_u : Fin (tgtDims u), ∑ col_v : Fin (tgtDims v),
          (∑ i_u : Fin (d_in + 1), ∑ α : Fin 2,
            bsMat K d_in (finProdFinEquiv (i_u, α)) (Fin.cast hdim_u_tgt col_u) *
            bsInvMat K d_out (Fin.cast hdim_v_tgt col_v)
              (finProdFinEquiv (⟨i_u.1 + ∑ j : Fin (n - 2), (i_sh j).1, by
                have hle := ht_sh_le' i_sh; have := i_u.2; dsimp [d_out, d_in] at hle this ⊢; omega⟩, α))) •
            tprod K (fun d => (Pi.single (expandUV i_sh col_u col_v d) (1 : K) : V d)))
    · exact hswap_all
    let eAll : (((j : Fin (n - 2)) → Fin (a_sh j)) × Fin (tgtDims u) × Fin (tgtDims v)) ≃
        (∀ d : Fin n, Fin (tgtDims d)) :=
      { toFun := fun ⟨i_sh, col_u, col_v⟩ => expandUV i_sh col_u col_v
        invFun := fun idx =>
          (fun j => Fin.cast (by simp only [tgtDims, concTgtDims, dif_pos j.2]) (idx ⟨j.1, by omega⟩),
           idx u, idx v)
        left_inv := fun ⟨i_sh, col_u, col_v⟩ =>
          Prod.ext
            (funext fun j => Fin.ext (by simp [expandUV, j.2]))
            (Prod.ext
              (Fin.ext (by simp [expandUV, show ¬ u.1 < n - 2 by dsimp [u]; omega]))
              (Fin.ext (by simp [expandUV, huv.symm, show ¬ v.1 < n - 2 by dsimp [v]; omega])))
        right_inv := fun idx => by
          funext d; ext
          dsimp only [expandUV]
          by_cases hd : d.1 < n - 2
          · rw [dif_pos hd]; rfl
          · rw [dif_neg hd]
            by_cases hdu : d = u
            · subst hdu; rw [dif_pos rfl]; rfl
            · have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h => hdu (Fin.ext h); dsimp [v]; omega)
              subst hdv; rw [dif_neg huv.symm]; rfl }
    have hsum_flat :
        (∑ i_sh : (j : Fin (n - 2)) → Fin (a_sh j), ∑ col_u : Fin (tgtDims u), ∑ col_v : Fin (tgtDims v),
          (∑ i_u : Fin (d_in + 1), ∑ α : Fin 2,
            bsMat K d_in (finProdFinEquiv (i_u, α)) (Fin.cast hdim_u_tgt col_u) *
            bsInvMat K d_out (Fin.cast hdim_v_tgt col_v)
              (finProdFinEquiv (⟨i_u.1 + ∑ j : Fin (n - 2), (i_sh j).1, by
                have hle := ht_sh_le' i_sh; have := i_u.2; dsimp [d_out, d_in] at hle this ⊢; omega⟩, α))) •
            tprod K (fun d => (Pi.single (expandUV i_sh col_u col_v d) (1 : K) : V d))) =
        ∑ p : (((j : Fin (n - 2)) → Fin (a_sh j)) × Fin (tgtDims u) × Fin (tgtDims v)),
          (∑ i_u : Fin (d_in + 1), ∑ α : Fin 2,
            bsMat K d_in (finProdFinEquiv (i_u, α)) (Fin.cast hdim_u_tgt p.2.1) *
            bsInvMat K d_out (Fin.cast hdim_v_tgt p.2.2)
              (finProdFinEquiv (⟨i_u.1 + ∑ j : Fin (n - 2), (p.1 j).1, by
                have hle := ht_sh_le' p.1; have := i_u.2; dsimp [d_out, d_in] at hle this ⊢; omega⟩, α))) •
            tprod K (fun d => (Pi.single (expandUV p.1 p.2.1 p.2.2 d) (1 : K) : V d)) := by
      symm
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i_sh _ => ?_
      rw [Fintype.sum_prod_type]
    refine hsum_flat.trans ?_
    refine Fintype.sum_equiv eAll _ _ fun ⟨i_sh, col_u, col_v⟩ => ?_
    congr 1
    have h4 := bs_4case_eval K (d_in := d_in) (d_out := d_out)
      (t_sh := ∑ j : Fin (n - 2), (i_sh j).1) (by have := ht_sh_le' i_sh; dsimp [d_out]; omega)
      (finSumFinEquiv.symm (Fin.cast hdim_u_tgt col_u))
      (finSumFinEquiv.symm (Fin.cast hdim_v_tgt col_v))
    simp only [Equiv.apply_symm_apply] at h4
    rw [h4]
    have hsh_eq : ∑ j : Fin (n - 2), (eAll (i_sh, col_u, col_v) ⟨j.1, by omega⟩).1 =
        ∑ j : Fin (n - 2), (i_sh j).1 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [eAll, expandUV]; rw [dif_pos j.2]; rfl
    have hu_eq : eAll (i_sh, col_u, col_v) u = col_u := by
      dsimp [eAll, expandUV]; rw [dif_neg (by dsimp [u]; omega), dif_pos rfl]
    have hv_eq : eAll (i_sh, col_u, col_v) v = col_v := by
      dsimp [eAll, expandUV]; rw [dif_neg (by dsimp [v]; omega), dif_neg huv.symm]
    dsimp only [coeffIso, concCoeffIso]
    rw [hsh_eq, hu_eq, hv_eq]
  exact ⟨0, GTCP34Sol.degenerates_of_restrict ⟨L, hT_iso_eq⟩⟩

lemma lem_concavity_degeneration {K : Type u} [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (_ha_sh : ∀ j, 0 < a_sh j) {b : ℕ} (hb : 2 ≤ b) :
    let u : Fin n := ⟨n - 2, by omega⟩
    let v : Fin n := ⟨n - 1, by omega⟩
    let extendLast (x : ℕ) : Fin (n - 1) → ℕ :=
      fun j => if hj : j.1 < n - 2 then a_sh ⟨j.1, hj⟩ else x
    let blocks : Fin 2 → TensorObj K n :=
      ![polyMulTensor K n (extendLast (b + 1)), polyMulTensor K n (extendLast (b - 1))]
    ∃ A_tgt : TensorObj K n,
      IsAlignedPartialSum A_tgt blocks ∧
      Degenerates A_tgt (TensorObj.kron (polyMulTensor K n (extendLast b)) (edgeTensor K u v 2)) := by
  intro u v extendLast blocks
  have huv : u ≠ v := fun h => by
    have := congrArg Fin.val h; dsimp [u, v] at this; omega
  set S_deg : ℕ := ∑ j : Fin (n - 2), (a_sh j - 1)
  have hout_x : ∀ x : ℕ, 0 < x → 1 + ∑ j : Fin (n - 1), (extendLast x j - 1) = S_deg + x := by
    intro x hx
    dsimp [extendLast, S_deg]
    have hn1 : (n - 2) + 1 = n - 1 := by omega
    let e : Fin ((n - 2) + 1) ≃ Fin (n - 1) := finCongr hn1
    rw [← e.sum_comp, Fin.sum_univ_castSucc]
    have h1 : ∑ j : Fin (n - 2),
        ((if hj : (e j.castSucc).1 < n - 2 then a_sh ⟨(e j.castSucc).1, hj⟩ else x) - 1) =
        ∑ j : Fin (n - 2), (a_sh j - 1) :=
      Finset.sum_congr rfl fun j _ => by simp [e, j.2]
    have h2 : (if hj : (e (Fin.last (n - 2))).1 < n - 2 then
        a_sh ⟨(e (Fin.last (n - 2))).1, hj⟩ else x) - 1 = x - 1 := by simp [e]
    rw [h1, h2]; omega
  set d_in : ℕ := b - 1
  set d_out : ℕ := S_deg + b - 1
  let tgtDims := concTgtDims hn3 a_sh b
  have hdim_u_tgt : tgtDims u = (d_in + 2) + d_in := concTgtDims_u hn3 a_sh b
  have hdim_v_tgt : tgtDims v = (d_out + 2) + d_out := concTgtDims_v hn3 a_sh b
  let w := concW hn3 a_sh b
  let coeffIso := concCoeffIso K hn3 a_sh b
  let V : Fin n → Type u := fun d => Fin (tgtDims d) → K
  let A_tgt : TensorObj K n :=
    { V := V
      t := ∑ idx : (∀ d : Fin n, Fin (tgtDims d)),
        if ∑ d : Fin n, w d (idx d) = 0 then
          coeffIso idx • tprod K (fun d => (Pi.single (idx d) (1 : K) : V d))
        else 0 }
  have hdeg_tgt_src : Degenerates A_tgt
      (TensorObj.kron (polyMulTensor K n (extendLast b)) (edgeTensor K u v 2)) := by
    change Degenerates (concATgt K hn3 a_sh b)
      (TensorObj.kron (polyMulTensor K n (concExtendLast a_sh b)) (edgeTensor K u v 2))
    exact GTCP34Sol.degenerates_trans (conc_deg_tgt_iso K hn3 a_sh b)
      (conc_deg_iso_src K hn3 a_sh hb)
  have hdim_blk0_u : polyDims (extendLast (b + 1)) u = d_in + 2 := by
    have hu1 : u.1 < n - 1 := by dsimp [u]; omega
    have hu2 : ¬ u.1 < n - 2 := by dsimp [u]; omega
    dsimp [polyDims, extendLast]; rw [dif_pos hu1, dif_neg hu2]; dsimp [d_in]; omega
  have hdim_blk1_u : polyDims (extendLast (b - 1)) u = d_in := by
    have hu1 : u.1 < n - 1 := by dsimp [u]; omega
    have hu2 : ¬ u.1 < n - 2 := by dsimp [u]; omega
    dsimp [polyDims, extendLast]; rw [dif_pos hu1, dif_neg hu2]
  have hdim_blk0_v : polyDims (extendLast (b + 1)) v = d_out + 2 := by
    have hv1 : ¬ v.1 < n - 1 := by dsimp [v]; omega
    dsimp [polyDims]; rw [dif_neg hv1, hout_x (b + 1) (by omega)]; dsimp [d_out]; omega
  have hdim_blk1_v : polyDims (extendLast (b - 1)) v = d_out := by
    have hv1 : ¬ v.1 < n - 1 := by dsimp [v]; omega
    dsimp [polyDims]; rw [dif_neg hv1, hout_x (b - 1) (by omega)]; dsimp [d_out]; omega
  have hdim_blk0_sh : ∀ d : Fin n, d.1 < n - 2 →
      tgtDims d = polyDims (extendLast (b + 1)) d := fun d hd => by
    have hd1 : d.1 < n - 1 := by omega
    dsimp [tgtDims, concTgtDims, polyDims, extendLast]; rw [dif_pos hd, dif_pos hd1, dif_pos hd]
  have hdim_blk1_sh : ∀ d : Fin n, d.1 < n - 2 →
      tgtDims d = polyDims (extendLast (b - 1)) d := fun d hd => by
    have hd1 : d.1 < n - 1 := by omega
    dsimp [tgtDims, concTgtDims, polyDims, extendLast]; rw [dif_pos hd, dif_pos hd1, dif_pos hd]
  let incU : ∀ h : Fin 2, (blocks h).V u →ₗ[K] A_tgt.V u := fun h =>
    match h with
    | ⟨0, _⟩ =>
      { toFun := fun g col =>
          match (finSumFinEquiv (m := d_in + 2) (n := d_in)).symm (Fin.cast hdim_u_tgt col) with
          | .inl r => g (Fin.cast hdim_blk0_u.symm r)
          | .inr _ => 0
        map_add' := fun x y => by
          funext col
          change (match (finSumFinEquiv (m := d_in + 2) (n := d_in)).symm (Fin.cast hdim_u_tgt col) with
              | .inl r => x (Fin.cast hdim_blk0_u.symm r) + y (Fin.cast hdim_blk0_u.symm r)
              | .inr _ => 0) =
            (match (finSumFinEquiv (m := d_in + 2) (n := d_in)).symm (Fin.cast hdim_u_tgt col) with
              | .inl r => x (Fin.cast hdim_blk0_u.symm r)
              | .inr _ => 0) +
            (match (finSumFinEquiv (m := d_in + 2) (n := d_in)).symm (Fin.cast hdim_u_tgt col) with
              | .inl r => y (Fin.cast hdim_blk0_u.symm r)
              | .inr _ => 0)
          rcases (finSumFinEquiv (m := d_in + 2) (n := d_in)).symm (Fin.cast hdim_u_tgt col) with r | j
          · rfl
          · exact (add_zero (0 : K)).symm
        map_smul' := fun c x => by
          funext col
          change (match (finSumFinEquiv (m := d_in + 2) (n := d_in)).symm (Fin.cast hdim_u_tgt col) with
              | .inl r => c * x (Fin.cast hdim_blk0_u.symm r)
              | .inr _ => 0) =
            c * (match (finSumFinEquiv (m := d_in + 2) (n := d_in)).symm (Fin.cast hdim_u_tgt col) with
              | .inl r => x (Fin.cast hdim_blk0_u.symm r)
              | .inr _ => 0)
          rcases (finSumFinEquiv (m := d_in + 2) (n := d_in)).symm (Fin.cast hdim_u_tgt col) with r | j
          · rfl
          · exact (mul_zero c).symm }
    | ⟨1, _⟩ =>
      { toFun := fun g col =>
          match (finSumFinEquiv (m := d_in + 2) (n := d_in)).symm (Fin.cast hdim_u_tgt col) with
          | .inl _ => 0
          | .inr j => g (Fin.cast hdim_blk1_u.symm j)
        map_add' := fun x y => by
          funext col
          change (match (finSumFinEquiv (m := d_in + 2) (n := d_in)).symm (Fin.cast hdim_u_tgt col) with
              | .inl _ => 0
              | .inr j => x (Fin.cast hdim_blk1_u.symm j) + y (Fin.cast hdim_blk1_u.symm j)) =
            (match (finSumFinEquiv (m := d_in + 2) (n := d_in)).symm (Fin.cast hdim_u_tgt col) with
              | .inl _ => 0
              | .inr j => x (Fin.cast hdim_blk1_u.symm j)) +
            (match (finSumFinEquiv (m := d_in + 2) (n := d_in)).symm (Fin.cast hdim_u_tgt col) with
              | .inl _ => 0
              | .inr j => y (Fin.cast hdim_blk1_u.symm j))
          rcases (finSumFinEquiv (m := d_in + 2) (n := d_in)).symm (Fin.cast hdim_u_tgt col) with r | j
          · exact (add_zero (0 : K)).symm
          · rfl
        map_smul' := fun c x => by
          funext col
          change (match (finSumFinEquiv (m := d_in + 2) (n := d_in)).symm (Fin.cast hdim_u_tgt col) with
              | .inl _ => 0
              | .inr j => c * x (Fin.cast hdim_blk1_u.symm j)) =
            c * (match (finSumFinEquiv (m := d_in + 2) (n := d_in)).symm (Fin.cast hdim_u_tgt col) with
              | .inl _ => 0
              | .inr j => x (Fin.cast hdim_blk1_u.symm j))
          rcases (finSumFinEquiv (m := d_in + 2) (n := d_in)).symm (Fin.cast hdim_u_tgt col) with r | j
          · exact (mul_zero c).symm
          · rfl }
  let projU_blk : ∀ h : Fin 2, A_tgt.V u →ₗ[K] (blocks h).V u := fun h =>
    match h with
    | ⟨0, _⟩ =>
      { toFun := fun g r => g (Fin.cast hdim_u_tgt.symm (finSumFinEquiv (.inl (Fin.cast hdim_blk0_u r))))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    | ⟨1, _⟩ =>
      { toFun := fun g j => g (Fin.cast hdim_u_tgt.symm (finSumFinEquiv (.inr (Fin.cast hdim_blk1_u j))))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  let incV : ∀ h : Fin 2, (blocks h).V v →ₗ[K] A_tgt.V v := fun h =>
    match h with
    | ⟨0, _⟩ =>
      { toFun := fun g col =>
          match (finSumFinEquiv (m := d_out + 2) (n := d_out)).symm (Fin.cast hdim_v_tgt col) with
          | .inl r => g (Fin.cast hdim_blk0_v.symm r)
          | .inr _ => 0
        map_add' := fun x y => by
          funext col
          change (match (finSumFinEquiv (m := d_out + 2) (n := d_out)).symm (Fin.cast hdim_v_tgt col) with
              | .inl r => x (Fin.cast hdim_blk0_v.symm r) + y (Fin.cast hdim_blk0_v.symm r)
              | .inr _ => 0) =
            (match (finSumFinEquiv (m := d_out + 2) (n := d_out)).symm (Fin.cast hdim_v_tgt col) with
              | .inl r => x (Fin.cast hdim_blk0_v.symm r)
              | .inr _ => 0) +
            (match (finSumFinEquiv (m := d_out + 2) (n := d_out)).symm (Fin.cast hdim_v_tgt col) with
              | .inl r => y (Fin.cast hdim_blk0_v.symm r)
              | .inr _ => 0)
          rcases (finSumFinEquiv (m := d_out + 2) (n := d_out)).symm (Fin.cast hdim_v_tgt col) with r | j
          · rfl
          · exact (add_zero (0 : K)).symm
        map_smul' := fun c x => by
          funext col
          change (match (finSumFinEquiv (m := d_out + 2) (n := d_out)).symm (Fin.cast hdim_v_tgt col) with
              | .inl r => c * x (Fin.cast hdim_blk0_v.symm r)
              | .inr _ => 0) =
            c * (match (finSumFinEquiv (m := d_out + 2) (n := d_out)).symm (Fin.cast hdim_v_tgt col) with
              | .inl r => x (Fin.cast hdim_blk0_v.symm r)
              | .inr _ => 0)
          rcases (finSumFinEquiv (m := d_out + 2) (n := d_out)).symm (Fin.cast hdim_v_tgt col) with r | j
          · rfl
          · exact (mul_zero c).symm }
    | ⟨1, _⟩ =>
      { toFun := fun g col =>
          match (finSumFinEquiv (m := d_out + 2) (n := d_out)).symm (Fin.cast hdim_v_tgt col) with
          | .inl _ => 0
          | .inr j => g (Fin.cast hdim_blk1_v.symm j)
        map_add' := fun x y => by
          funext col
          change (match (finSumFinEquiv (m := d_out + 2) (n := d_out)).symm (Fin.cast hdim_v_tgt col) with
              | .inl _ => 0
              | .inr j => x (Fin.cast hdim_blk1_v.symm j) + y (Fin.cast hdim_blk1_v.symm j)) =
            (match (finSumFinEquiv (m := d_out + 2) (n := d_out)).symm (Fin.cast hdim_v_tgt col) with
              | .inl _ => 0
              | .inr j => x (Fin.cast hdim_blk1_v.symm j)) +
            (match (finSumFinEquiv (m := d_out + 2) (n := d_out)).symm (Fin.cast hdim_v_tgt col) with
              | .inl _ => 0
              | .inr j => y (Fin.cast hdim_blk1_v.symm j))
          rcases (finSumFinEquiv (m := d_out + 2) (n := d_out)).symm (Fin.cast hdim_v_tgt col) with r | j
          · exact (add_zero (0 : K)).symm
          · rfl
        map_smul' := fun c x => by
          funext col
          change (match (finSumFinEquiv (m := d_out + 2) (n := d_out)).symm (Fin.cast hdim_v_tgt col) with
              | .inl _ => 0
              | .inr j => c * x (Fin.cast hdim_blk1_v.symm j)) =
            c * (match (finSumFinEquiv (m := d_out + 2) (n := d_out)).symm (Fin.cast hdim_v_tgt col) with
              | .inl _ => 0
              | .inr j => x (Fin.cast hdim_blk1_v.symm j))
          rcases (finSumFinEquiv (m := d_out + 2) (n := d_out)).symm (Fin.cast hdim_v_tgt col) with r | j
          · exact (mul_zero c).symm
          · rfl }
  let projV_blk : ∀ h : Fin 2, A_tgt.V v →ₗ[K] (blocks h).V v := fun h =>
    match h with
    | ⟨0, _⟩ =>
      { toFun := fun g r => g (Fin.cast hdim_v_tgt.symm (finSumFinEquiv (.inl (Fin.cast hdim_blk0_v r))))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    | ⟨1, _⟩ =>
      { toFun := fun g j => g (Fin.cast hdim_v_tgt.symm (finSumFinEquiv (.inr (Fin.cast hdim_blk1_v j))))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  let g_al : ∀ h : Fin 2, ∀ d : Fin n, (blocks h).V d →ₗ[K] A_tgt.V d := fun h d =>
    match h with
    | ⟨0, _⟩ =>
      if hd : d.1 < n - 2 then
        { toFun := fun g col => g (Fin.cast (hdim_blk0_sh d hd) col)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      else if hdu : d = u then hdu ▸ incU 0
      else
        have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h => hdu (Fin.ext h); dsimp [v]; omega)
        hdv ▸ incV 0
    | ⟨1, _⟩ =>
      if hd : d.1 < n - 2 then
        { toFun := fun g col => g (Fin.cast (hdim_blk1_sh d hd) col)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      else if hdu : d = u then hdu ▸ incU 1
      else
        have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h => hdu (Fin.ext h); dsimp [v]; omega)
        hdv ▸ incV 1
  have halign_A : IsAlignedPartialSum A_tgt blocks := by
    refine ⟨g_al, ?_, ?_, ?_⟩
    · intro h d hd
      fin_cases h
      · dsimp only [g_al]; rw [dif_pos hd]
        exact ⟨fun x y heq => by funext p; exact congrFun heq (Fin.cast (hdim_blk0_sh d hd).symm p) |>.trans (by simp),
               fun y => ⟨fun p => y (Fin.cast (hdim_blk0_sh d hd).symm p), by funext col; simp⟩⟩
      · dsimp only [g_al]; rw [dif_pos hd]
        exact ⟨fun x y heq => by funext p; exact congrFun heq (Fin.cast (hdim_blk1_sh d hd).symm p) |>.trans (by simp),
               fun y => ⟨fun p => y (Fin.cast (hdim_blk1_sh d hd).symm p), by funext col; simp⟩⟩
    · intro d hd
      rcases eq_or_lt_of_le hd with hdu_val | hdv_val
      · have hdu : d = u := Fin.ext (by dsimp [u]; omega)
        subst hdu
        refine GTCP35.iSupIndep_of_proj (fun h => g_al h u) projU_blk fun h₁ h₂ x => ?_
        have hg_u : ∀ h : Fin 2, g_al h u = incU h := fun h => by
          match h with
          | ⟨0, _⟩ => dsimp only [g_al]; rw [dif_neg (by dsimp [u]; omega), dif_pos rfl]
          | ⟨1, _⟩ => dsimp only [g_al]; rw [dif_neg (by dsimp [u]; omega), dif_pos rfl]
        rw [hg_u h₁]
        match h₁, h₂ with
        | ⟨0, _⟩, ⟨0, _⟩ =>
          rw [dif_pos rfl]; funext r
          change (match (finSumFinEquiv (m := d_in + 2) (n := d_in)).symm
              (Fin.cast hdim_u_tgt (Fin.cast hdim_u_tgt.symm (finSumFinEquiv (.inl (Fin.cast hdim_blk0_u r))))) with
            | .inl r' => x (Fin.cast hdim_blk0_u.symm r')
            | .inr _ => 0) = x r
          rw [Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
          dsimp only; rw [Fin.cast_cast, Fin.cast_eq_self]
        | ⟨0, _⟩, ⟨1, _⟩ =>
          rw [dif_neg (fun h => by cases h)]; funext r
          change (match (finSumFinEquiv (m := d_in + 2) (n := d_in)).symm
              (Fin.cast hdim_u_tgt (Fin.cast hdim_u_tgt.symm (finSumFinEquiv (.inr (Fin.cast hdim_blk1_u r))))) with
            | .inl r' => x (Fin.cast hdim_blk0_u.symm r')
            | .inr _ => 0) = 0
          rw [Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
        | ⟨1, _⟩, ⟨0, _⟩ =>
          rw [dif_neg (fun h => by cases h)]; funext r
          change (match (finSumFinEquiv (m := d_in + 2) (n := d_in)).symm
              (Fin.cast hdim_u_tgt (Fin.cast hdim_u_tgt.symm (finSumFinEquiv (.inl (Fin.cast hdim_blk0_u r))))) with
            | .inl _ => 0
            | .inr j' => x (Fin.cast hdim_blk1_u.symm j')) = 0
          rw [Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
        | ⟨1, _⟩, ⟨1, _⟩ =>
          rw [dif_pos rfl]; funext r
          change (match (finSumFinEquiv (m := d_in + 2) (n := d_in)).symm
              (Fin.cast hdim_u_tgt (Fin.cast hdim_u_tgt.symm (finSumFinEquiv (.inr (Fin.cast hdim_blk1_u r))))) with
            | .inl _ => 0
            | .inr j' => x (Fin.cast hdim_blk1_u.symm j')) = x r
          rw [Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
          dsimp only; rw [Fin.cast_cast, Fin.cast_eq_self]
      · have hdv : d = v := Fin.ext (by have := d.2; dsimp [v]; omega)
        subst hdv
        refine GTCP35.iSupIndep_of_proj (fun h => g_al h v) projV_blk fun h₁ h₂ x => ?_
        have hg_v : ∀ h : Fin 2, g_al h v = incV h := fun h => by
          match h with
          | ⟨0, _⟩ => dsimp only [g_al]; rw [dif_neg (by dsimp [v]; omega), dif_neg huv.symm]
          | ⟨1, _⟩ => dsimp only [g_al]; rw [dif_neg (by dsimp [v]; omega), dif_neg huv.symm]
        rw [hg_v h₁]
        match h₁, h₂ with
        | ⟨0, _⟩, ⟨0, _⟩ =>
          rw [dif_pos rfl]; funext r
          change (match (finSumFinEquiv (m := d_out + 2) (n := d_out)).symm
              (Fin.cast hdim_v_tgt (Fin.cast hdim_v_tgt.symm (finSumFinEquiv (.inl (Fin.cast hdim_blk0_v r))))) with
            | .inl r' => x (Fin.cast hdim_blk0_v.symm r')
            | .inr _ => 0) = x r
          rw [Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
          dsimp only; rw [Fin.cast_cast, Fin.cast_eq_self]
        | ⟨0, _⟩, ⟨1, _⟩ =>
          rw [dif_neg (fun h => by cases h)]; funext r
          change (match (finSumFinEquiv (m := d_out + 2) (n := d_out)).symm
              (Fin.cast hdim_v_tgt (Fin.cast hdim_v_tgt.symm (finSumFinEquiv (.inr (Fin.cast hdim_blk1_v r))))) with
            | .inl r' => x (Fin.cast hdim_blk0_v.symm r')
            | .inr _ => 0) = 0
          rw [Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
        | ⟨1, _⟩, ⟨0, _⟩ =>
          rw [dif_neg (fun h => by cases h)]; funext r
          change (match (finSumFinEquiv (m := d_out + 2) (n := d_out)).symm
              (Fin.cast hdim_v_tgt (Fin.cast hdim_v_tgt.symm (finSumFinEquiv (.inl (Fin.cast hdim_blk0_v r))))) with
            | .inl _ => 0
            | .inr j' => x (Fin.cast hdim_blk1_v.symm j')) = 0
          rw [Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
        | ⟨1, _⟩, ⟨1, _⟩ =>
          rw [dif_pos rfl]; funext r
          change (match (finSumFinEquiv (m := d_out + 2) (n := d_out)).symm
              (Fin.cast hdim_v_tgt (Fin.cast hdim_v_tgt.symm (finSumFinEquiv (.inr (Fin.cast hdim_blk1_v r))))) with
            | .inl _ => 0
            | .inr j' => x (Fin.cast hdim_blk1_v.symm j')) = x r
          rw [Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
          dsimp only; rw [Fin.cast_cast, Fin.cast_eq_self]
    · rw [Fin.sum_univ_two]
      have hterm0 : PiTensorProduct.map (g_al 0) (blocks 0).t =
          ∑ idx : (∀ d : Fin n, Fin (tgtDims d)),
            if (finSumFinEquiv.symm (Fin.cast hdim_u_tgt (idx u))).isLeft ∧
               (finSumFinEquiv.symm (Fin.cast hdim_v_tgt (idx v))).isLeft ∧
               (∑ d : Fin n, w d (idx d) = 0) then
              coeffIso idx • tprod K (fun d => (Pi.single (idx d) (1 : K) : V d))
            else 0 := by
        change PiTensorProduct.map (g_al 0) (polyMulTensor K n (extendLast (b + 1))).t = _
        change PiTensorProduct.map (g_al 0) (∑ i : ((j : Fin (n - 1)) → Fin (extendLast (b + 1) j)),
            tprod K (fun d => (Pi.single (polyIdx (extendLast (b + 1)) i d) (1 : K) :
              (blocks 0).V d))) = _
        rw [map_sum]
        let emb0_fn : ((j : Fin (n - 1)) → Fin (extendLast (b + 1) j)) →
            (∀ d : Fin n, Fin (tgtDims d)) := fun i d =>
          if hd : d.1 < n - 2 then
            Fin.cast (by simp only [tgtDims, concTgtDims, dif_pos hd] : tgtDims d = a_sh ⟨d.1, hd⟩).symm
              (Fin.cast (by simp only [extendLast, dif_pos hd]) (i ⟨d.1, by omega⟩))
          else if hdu : d = u then
            Fin.cast (by subst hdu; exact hdim_u_tgt.symm)
              (finSumFinEquiv (.inl (Fin.cast hdim_blk0_u (polyIdx (extendLast (b + 1)) i u))))
          else
            Fin.cast (by
              have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h => hdu (Fin.ext h); dsimp [v]; omega)
              subst hdv; exact hdim_v_tgt.symm)
              (finSumFinEquiv (.inl (Fin.cast hdim_blk0_v (polyIdx (extendLast (b + 1)) i v))))
        let emb0 : ((j : Fin (n - 1)) → Fin (extendLast (b + 1) j)) ↪
            (∀ d : Fin n, Fin (tgtDims d)) :=
          ⟨emb0_fn,
           fun i₁ i₂ h => by
             funext j; ext
             by_cases hj : j.1 < n - 2
             · have hv := congrArg Fin.val (congrFun h ⟨j.1, by omega⟩)
               simp only [emb0_fn, dif_pos hj, Fin.val_cast] at hv
               exact hv
             · have hval_j : j.1 = n - 2 := by have := j.2; omega
               have hj_eq : j = ⟨n - 2, by omega⟩ := Fin.ext hval_j
               rw [hj_eq]
               have hv := congrArg Fin.val (congrFun h u)
               have hnot_u : ¬ u.1 < n - 2 := by dsimp [u]; omega
               simp only [emb0_fn, dif_neg hnot_u, ↓reduceDIte] at hv
               have hfeq : finSumFinEquiv (m := d_in + 2) (n := d_in)
                   (.inl (Fin.cast hdim_blk0_u (polyIdx (extendLast (b + 1)) i₁ u))) =
                   finSumFinEquiv (.inl (Fin.cast hdim_blk0_u (polyIdx (extendLast (b + 1)) i₂ u))) :=
                 Fin.ext hv
               have hsum_eq := finSumFinEquiv.injective hfeq
               have hval := congrArg (fun x => match x with | .inl r => r.1 | .inr _ => 0) hsum_eq
               have hu1 : u.1 < n - 1 := by dsimp [u]; omega
               simp only [Fin.val_cast, polyIdx, dif_pos hu1] at hval
               exact hval⟩
        have hg0_sh : ∀ (d : Fin n) (hd : d.1 < n - 2) (g : Fin (polyDims (extendLast (b + 1)) d) → K) col,
            g_al 0 d g col = g (Fin.cast (hdim_blk0_sh d hd) col) := fun d hd g col => by
          dsimp only [g_al]; rw [dif_pos hd]; rfl
        have hg0_u : ∀ (g : Fin (polyDims (extendLast (b + 1)) u) → K), g_al 0 u g = incU 0 g := fun g => by
          dsimp only [g_al]; rw [dif_neg (by dsimp [u]; omega), dif_pos rfl]
        have hg0_v : ∀ (g : Fin (polyDims (extendLast (b + 1)) v) → K), g_al 0 v g = incV 0 g := fun g => by
          dsimp only [g_al]; rw [dif_neg (by dsimp [v]; omega), dif_neg huv.symm]
        have hterm0_each : ∀ i,
            PiTensorProduct.map (g_al 0)
              (tprod K (fun d => (Pi.single (polyIdx (extendLast (b + 1)) i d) (1 : K) : (blocks 0).V d))) =
            tprod K (fun d => (Pi.single (emb0 i d) (1 : K) : V d)) := fun i => by
          erw [PiTensorProduct.map_tprod]
          congr 1; funext d; funext col
          by_cases hd2 : d.1 < n - 2
          · rw [hg0_sh d hd2]
            change (Pi.single (polyIdx (extendLast (b + 1)) i d) (1 : K) :
                Fin (polyDims (extendLast (b + 1)) d) → K) (Fin.cast (hdim_blk0_sh d hd2) col) =
              (Pi.single (emb0_fn i d) (1 : K) : V d) col
            dsimp only [emb0_fn]; rw [dif_pos hd2, Pi.single_apply, Pi.single_apply]
            have heq_iff : Fin.cast (hdim_blk0_sh d hd2) col = polyIdx (extendLast (b + 1)) i d ↔
                col = Fin.cast (by simp only [tgtDims, concTgtDims, dif_pos hd2] : tgtDims d = a_sh ⟨d.1, hd2⟩).symm
                  (Fin.cast (by simp only [extendLast, dif_pos hd2]) (i ⟨d.1, by omega⟩)) := by
              constructor <;> intro h <;> ext <;>
                have hv := congrArg Fin.val h <;>
                simp only [Fin.val_cast, polyIdx, dif_pos (by omega : d.1 < n - 1)] at hv ⊢ <;>
                exact hv
            exact if_congr heq_iff rfl rfl
          · by_cases hdu : d = u
            · subst hdu; rw [hg0_u]
              change incU 0 (Pi.single (polyIdx (extendLast (b + 1)) i u) (1 : K) : (blocks 0).V u) col =
                (Pi.single (emb0_fn i u) (1 : K) : V u) col
              have hemb_u : emb0_fn i u = Fin.cast hdim_u_tgt.symm
                  (finSumFinEquiv (.inl (Fin.cast hdim_blk0_u (polyIdx (extendLast (b + 1)) i u)))) := by
                dsimp only [emb0_fn]; rw [dif_neg hd2, dif_pos rfl]
              rw [hemb_u]
              dsimp only [incU, LinearMap.coe_mk, AddHom.coe_mk]
              rcases hcol : finSumFinEquiv.symm (Fin.cast hdim_u_tgt col) with r | j
              · dsimp only; rw [Pi.single_apply, Pi.single_apply]
                have hiff : Fin.cast hdim_blk0_u.symm r = polyIdx (extendLast (b + 1)) i u ↔
                    col = Fin.cast hdim_u_tgt.symm (finSumFinEquiv (.inl (Fin.cast hdim_blk0_u
                      (polyIdx (extendLast (b + 1)) i u)))) := by
                  have hc_eq : col = Fin.cast hdim_u_tgt.symm (finSumFinEquiv (.inl r)) := by
                    have := congrArg (Fin.cast hdim_u_tgt.symm ∘ finSumFinEquiv) hcol
                    simpa using this
                  rw [hc_eq]
                  constructor <;> intro h
                  · have h1 := congrArg (Fin.cast hdim_blk0_u) h
                    simp only [Fin.cast_cast, Fin.cast_eq_self] at h1
                    rw [h1]
                  · have h1 := congrArg (finSumFinEquiv.symm ∘ Fin.cast hdim_u_tgt) h
                    simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply] at h1
                    have h2 := Sum.inl.inj h1
                    ext; simpa using congrArg Fin.val h2
                exact if_congr hiff rfl rfl
              · rw [Pi.single_eq_of_ne]
                intro h
                have h1 := congrArg (finSumFinEquiv.symm ∘ Fin.cast hdim_u_tgt) h
                simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply] at h1
                rw [h1] at hcol; cases hcol
            · have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h => hdu (Fin.ext h); dsimp [v]; omega)
              subst hdv; rw [hg0_v]
              change incV 0 (Pi.single (polyIdx (extendLast (b + 1)) i v) (1 : K) : (blocks 0).V v) col =
                (Pi.single (emb0_fn i v) (1 : K) : V v) col
              have hemb_v : emb0_fn i v = Fin.cast hdim_v_tgt.symm
                  (finSumFinEquiv (.inl (Fin.cast hdim_blk0_v (polyIdx (extendLast (b + 1)) i v)))) := by
                dsimp only [emb0_fn]; rw [dif_neg hd2, dif_neg huv.symm]
              rw [hemb_v]
              dsimp only [incV, LinearMap.coe_mk, AddHom.coe_mk]
              rcases hcol : finSumFinEquiv.symm (Fin.cast hdim_v_tgt col) with r | j
              · dsimp only; rw [Pi.single_apply, Pi.single_apply]
                have hiff : Fin.cast hdim_blk0_v.symm r = polyIdx (extendLast (b + 1)) i v ↔
                    col = Fin.cast hdim_v_tgt.symm (finSumFinEquiv (.inl (Fin.cast hdim_blk0_v
                      (polyIdx (extendLast (b + 1)) i v)))) := by
                  have hc_eq : col = Fin.cast hdim_v_tgt.symm (finSumFinEquiv (.inl r)) := by
                    have := congrArg (Fin.cast hdim_v_tgt.symm ∘ finSumFinEquiv) hcol
                    simpa using this
                  rw [hc_eq]
                  constructor <;> intro h
                  · have h1 := congrArg (Fin.cast hdim_blk0_v) h
                    simp only [Fin.cast_cast, Fin.cast_eq_self] at h1
                    rw [h1]
                  · have h1 := congrArg (finSumFinEquiv.symm ∘ Fin.cast hdim_v_tgt) h
                    simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply] at h1
                    have h2 := Sum.inl.inj h1
                    ext; simpa using congrArg Fin.val h2
                exact if_congr hiff rfl rfl
              · rw [Pi.single_eq_of_ne]
                intro h
                have h1 := congrArg (finSumFinEquiv.symm ∘ Fin.cast hdim_v_tgt) h
                simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply] at h1
                rw [h1] at hcol; cases hcol
        simp_rw [hterm0_each]
        rw [← Finset.sum_map Finset.univ emb0
          (fun idx => tprod K (fun d => (Pi.single (idx d) (1 : K) : V d)))]
        rw [← Finset.sum_subset (s₁ := Finset.univ.map emb0) (Finset.subset_univ _)]
        · refine Finset.sum_congr rfl fun idx hidx => ?_
          obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hidx
          have hmem_c : (finSumFinEquiv.symm (Fin.cast hdim_u_tgt (emb0 i u))).isLeft ∧
              (finSumFinEquiv.symm (Fin.cast hdim_v_tgt (emb0 i v))).isLeft ∧
              ∑ d : Fin n, w d (emb0 i d) = 0 := by
            have hu_l : finSumFinEquiv.symm (Fin.cast hdim_u_tgt (emb0 i u)) =
                .inl (Fin.cast hdim_blk0_u (polyIdx (extendLast (b + 1)) i u)) := by
              change finSumFinEquiv.symm (Fin.cast hdim_u_tgt (if h : u.1 < n - 2 then _ else if hdu : u = u then _ else _)) = _
              rw [dif_neg (by dsimp [u]; omega), dif_pos rfl, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
            have hv_l : finSumFinEquiv.symm (Fin.cast hdim_v_tgt (emb0 i v)) =
                .inl (Fin.cast hdim_blk0_v (polyIdx (extendLast (b + 1)) i v)) := by
              change finSumFinEquiv.symm (Fin.cast hdim_v_tgt (if h : v.1 < n - 2 then _ else if hdu : v = u then _ else _)) = _
              rw [dif_neg (by dsimp [v]; omega), dif_neg huv.symm, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
            refine ⟨by rw [hu_l]; rfl, by rw [hv_l]; rfl, ?_⟩
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
              ← Finset.add_sum_erase (Finset.univ.erase u) _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
            have hrest : ∑ d ∈ (Finset.univ.erase u).erase v, w d (emb0 i d) = 0 :=
              Finset.sum_eq_zero fun d hd => by
                have hdv' : d ≠ v := Finset.ne_of_mem_erase hd
                have hdu' : d ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hd)
                exact concW_ne hn3 a_sh b hdu' hdv' (emb0 i d)
            rw [hrest, add_zero]
            dsimp only [w]; rw [concW_u, concW_v, hu_l, hv_l]; ring
          have hcoeff1 : coeffIso (emb0 i) = 1 := by
            have hu_l : finSumFinEquiv.symm (Fin.cast hdim_u_tgt (emb0 i u)) =
                .inl (Fin.cast hdim_blk0_u (polyIdx (extendLast (b + 1)) i u)) := by
              change finSumFinEquiv.symm (Fin.cast hdim_u_tgt (if h : u.1 < n - 2 then _ else if hdu : u = u then _ else _)) = _
              rw [dif_neg (by dsimp [u]; omega), dif_pos rfl, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
            have hv_l : finSumFinEquiv.symm (Fin.cast hdim_v_tgt (emb0 i v)) =
                .inl (Fin.cast hdim_blk0_v (polyIdx (extendLast (b + 1)) i v)) := by
              change finSumFinEquiv.symm (Fin.cast hdim_v_tgt (if h : v.1 < n - 2 then _ else if hdu : v = u then _ else _)) = _
              rw [dif_neg (by dsimp [v]; omega), dif_neg huv.symm, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
            dsimp only [coeffIso, concCoeffIso]; rw [hu_l, hv_l]; dsimp only
            rw [if_pos]
            have hv1 : ¬ v.1 < n - 1 := by dsimp [v]; omega
            have hu1 : u.1 < n - 1 := by dsimp [u]; omega
            simp only [Fin.val_cast, polyIdx, dif_neg hv1, dif_pos hu1]
            have hemb_sh : ∀ j : Fin (n - 2), (emb0 i ⟨j.1, by omega⟩).1 = (i ⟨j.1, by omega⟩).1 := fun j => by
              change (emb0_fn i ⟨j.1, by omega⟩).1 = (i ⟨j.1, by omega⟩).1
              dsimp only [emb0_fn]; rw [dif_pos j.2]; simp
            simp_rw [hemb_sh]
            have hn1 : (n - 2) + 1 = n - 1 := by omega
            let e : Fin ((n - 2) + 1) ≃ Fin (n - 1) := finCongr hn1
            rw [← e.sum_comp, Fin.sum_univ_castSucc, add_comm]
            congr 1
          rw [if_pos hmem_c, hcoeff1, one_smul]
        · intro idx _ hnot
          by_cases hcond : (finSumFinEquiv.symm (Fin.cast hdim_u_tgt (idx u))).isLeft ∧
              (finSumFinEquiv.symm (Fin.cast hdim_v_tgt (idx v))).isLeft ∧
              (∑ d : Fin n, w d (idx d) = 0)
          · rcases hcond with ⟨hu_l, hv_l, hw_z⟩
            rcases hu : finSumFinEquiv.symm (Fin.cast hdim_u_tgt (idx u)) with iu | ju
            · rcases hv : finSumFinEquiv.symm (Fin.cast hdim_v_tgt (idx v)) with rv | jv
              · dsimp only [coeffIso, concCoeffIso]; rw [hu, hv]; dsimp only
                by_cases heq : rv.1 = iu.1 + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1
                · exfalso; apply hnot
                  let i_pre : (j : Fin (n - 1)) → Fin (extendLast (b + 1) j) := fun j =>
                    if hj : j.1 < n - 2 then
                      Fin.cast (by simp only [extendLast, dif_pos hj] :
                          extendLast (b + 1) j = a_sh ⟨j.1, hj⟩).symm
                        (Fin.cast (by simp only [tgtDims, concTgtDims, dif_pos hj]) (idx ⟨j.1, by omega⟩))
                    else Fin.cast (by simp only [extendLast, dif_neg hj]; dsimp [d_in]; omega) iu
                  have hi_sh : ∀ j : Fin (n - 2), (i_pre ⟨j.1, by omega⟩).1 = (idx ⟨j.1, by omega⟩).1 := fun j => by
                    dsimp only [i_pre]; rw [dif_pos j.2]; simp
                  have hi_last : (i_pre ⟨n - 2, by omega⟩).1 = iu.1 := by
                    dsimp only [i_pre]; rw [dif_neg (lt_irrefl _)]; simp
                  refine Finset.mem_map.mpr ⟨i_pre, Finset.mem_univ _, funext fun d => ?_⟩
                  ext
                  change (emb0_fn i_pre d).1 = (idx d).1
                  dsimp only [emb0_fn]
                  by_cases hd2 : d.1 < n - 2
                  · rw [dif_pos hd2]; simp only [i_pre, dif_pos hd2, Fin.val_cast]
                  · rw [dif_neg hd2]
                    by_cases hdu : d = u
                    · subst hdu; rw [dif_pos rfl]
                      have h1 := congrArg (Fin.cast hdim_u_tgt.symm ∘ finSumFinEquiv) hu
                      simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, Equiv.apply_symm_apply] at h1
                      rw [h1]
                      congr 1; congr 1; apply congrArg finSumFinEquiv; apply congrArg Sum.inl; ext
                      have hu1 : u.1 < n - 1 := by dsimp [u]; omega
                      simp only [Fin.val_cast, polyIdx, dif_pos hu1]
                      exact hi_last
                    · have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h => hdu (Fin.ext h); dsimp [v]; omega)
                      subst hdv; rw [dif_neg huv.symm]
                      have h1 := congrArg (Fin.cast hdim_v_tgt.symm ∘ finSumFinEquiv) hv
                      simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, Equiv.apply_symm_apply] at h1
                      rw [h1]
                      congr 1; congr 1; apply congrArg finSumFinEquiv; apply congrArg Sum.inl; ext
                      have hv1 : ¬ v.1 < n - 1 := by dsimp [v]; omega
                      simp only [Fin.val_cast, polyIdx, dif_neg hv1]
                      rw [heq]
                      have hn1 : (n - 2) + 1 = n - 1 := by omega
                      let e : Fin ((n - 2) + 1) ≃ Fin (n - 1) := finCongr hn1
                      rw [← e.sum_comp, Fin.sum_univ_castSucc, add_comm]
                      rw [show (i_pre (e (Fin.last (n - 2)))).1 = iu.1 from hi_last]
                      congr 1
                      exact Finset.sum_congr rfl fun j _ => hi_sh j
                · rw [if_neg heq, zero_smul]; split_ifs <;> rfl
              · rw [hv] at hv_l; exact False.elim (Bool.false_ne_true hv_l)
            · rw [hu] at hu_l; exact False.elim (Bool.false_ne_true hu_l)
          · rw [if_neg hcond]
      have hterm1 : PiTensorProduct.map (g_al 1) (blocks 1).t =
          ∑ idx : (∀ d : Fin n, Fin (tgtDims d)),
            if (finSumFinEquiv.symm (Fin.cast hdim_u_tgt (idx u))).isRight ∧
               (finSumFinEquiv.symm (Fin.cast hdim_v_tgt (idx v))).isRight ∧
               (∑ d : Fin n, w d (idx d) = 0) then
              coeffIso idx • tprod K (fun d => (Pi.single (idx d) (1 : K) : V d))
            else 0 := by
        change PiTensorProduct.map (g_al 1) (polyMulTensor K n (extendLast (b - 1))).t = _
        change PiTensorProduct.map (g_al 1) (∑ i : ((j : Fin (n - 1)) → Fin (extendLast (b - 1) j)),
            tprod K (fun d => (Pi.single (polyIdx (extendLast (b - 1)) i d) (1 : K) :
              (blocks 1).V d))) = _
        rw [map_sum]
        let emb1_fn : ((j : Fin (n - 1)) → Fin (extendLast (b - 1) j)) →
            (∀ d : Fin n, Fin (tgtDims d)) := fun i d =>
          if hd : d.1 < n - 2 then
            Fin.cast (by simp only [tgtDims, concTgtDims, dif_pos hd] : tgtDims d = a_sh ⟨d.1, hd⟩).symm
              (Fin.cast (by simp only [extendLast, dif_pos hd]) (i ⟨d.1, by omega⟩))
          else if hdu : d = u then
            Fin.cast (by subst hdu; exact hdim_u_tgt.symm)
              (finSumFinEquiv (.inr (Fin.cast hdim_blk1_u (polyIdx (extendLast (b - 1)) i u))))
          else
            Fin.cast (by
              have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h => hdu (Fin.ext h); dsimp [v]; omega)
              subst hdv; exact hdim_v_tgt.symm)
              (finSumFinEquiv (.inr (Fin.cast hdim_blk1_v (polyIdx (extendLast (b - 1)) i v))))
        let emb1 : ((j : Fin (n - 1)) → Fin (extendLast (b - 1) j)) ↪
            (∀ d : Fin n, Fin (tgtDims d)) :=
          ⟨emb1_fn,
           fun i₁ i₂ h => by
             funext j; ext
             by_cases hj : j.1 < n - 2
             · have hv := congrArg Fin.val (congrFun h ⟨j.1, by omega⟩)
               simp only [emb1_fn, dif_pos hj, Fin.val_cast] at hv
               exact hv
             · have hval_j : j.1 = n - 2 := by have := j.2; omega
               have hj_eq : j = ⟨n - 2, by omega⟩ := Fin.ext hval_j
               rw [hj_eq]
               have hv := congrArg Fin.val (congrFun h u)
               have hnot_u : ¬ u.1 < n - 2 := by dsimp [u]; omega
               simp only [emb1_fn, dif_neg hnot_u, ↓reduceDIte] at hv
               have hfeq : finSumFinEquiv (m := d_in + 2) (n := d_in)
                   (.inr (Fin.cast hdim_blk1_u (polyIdx (extendLast (b - 1)) i₁ u))) =
                   finSumFinEquiv (.inr (Fin.cast hdim_blk1_u (polyIdx (extendLast (b - 1)) i₂ u))) :=
                 Fin.ext hv
               have hsum_eq := finSumFinEquiv.injective hfeq
               have hval := congrArg (fun x => match x with | .inl _ => 0 | .inr r => r.1) hsum_eq
               have hu1 : u.1 < n - 1 := by dsimp [u]; omega
               simp only [Fin.val_cast, polyIdx, dif_pos hu1] at hval
               exact hval⟩
        have hg1_sh : ∀ (d : Fin n) (hd : d.1 < n - 2) (g : Fin (polyDims (extendLast (b - 1)) d) → K) col,
            g_al 1 d g col = g (Fin.cast (hdim_blk1_sh d hd) col) := fun d hd g col => by
          dsimp only [g_al]; rw [dif_pos hd]; rfl
        have hg1_u : ∀ (g : Fin (polyDims (extendLast (b - 1)) u) → K), g_al 1 u g = incU 1 g := fun g => by
          dsimp only [g_al]; rw [dif_neg (by dsimp [u]; omega), dif_pos rfl]
        have hg1_v : ∀ (g : Fin (polyDims (extendLast (b - 1)) v) → K), g_al 1 v g = incV 1 g := fun g => by
          dsimp only [g_al]; rw [dif_neg (by dsimp [v]; omega), dif_neg huv.symm]
        have hterm1_each : ∀ i,
            PiTensorProduct.map (g_al 1)
              (tprod K (fun d => (Pi.single (polyIdx (extendLast (b - 1)) i d) (1 : K) : (blocks 1).V d))) =
            tprod K (fun d => (Pi.single (emb1 i d) (1 : K) : V d)) := fun i => by
          erw [PiTensorProduct.map_tprod]
          congr 1; funext d; funext col
          by_cases hd2 : d.1 < n - 2
          · rw [hg1_sh d hd2]
            change (Pi.single (polyIdx (extendLast (b - 1)) i d) (1 : K) :
                Fin (polyDims (extendLast (b - 1)) d) → K) (Fin.cast (hdim_blk1_sh d hd2) col) =
              (Pi.single (emb1_fn i d) (1 : K) : V d) col
            dsimp only [emb1_fn]; rw [dif_pos hd2, Pi.single_apply, Pi.single_apply]
            have heq_iff : Fin.cast (hdim_blk1_sh d hd2) col = polyIdx (extendLast (b - 1)) i d ↔
                col = Fin.cast (by simp only [tgtDims, concTgtDims, dif_pos hd2] : tgtDims d = a_sh ⟨d.1, hd2⟩).symm
                  (Fin.cast (by simp only [extendLast, dif_pos hd2]) (i ⟨d.1, by omega⟩)) := by
              constructor <;> intro h <;> ext <;>
                have hv := congrArg Fin.val h <;>
                simp only [Fin.val_cast, polyIdx, dif_pos (by omega : d.1 < n - 1)] at hv ⊢ <;>
                exact hv
            exact if_congr heq_iff rfl rfl
          · by_cases hdu : d = u
            · subst hdu; rw [hg1_u]
              change incU 1 (Pi.single (polyIdx (extendLast (b - 1)) i u) (1 : K) : (blocks 1).V u) col =
                (Pi.single (emb1_fn i u) (1 : K) : V u) col
              have hemb_u : emb1_fn i u = Fin.cast hdim_u_tgt.symm
                  (finSumFinEquiv (.inr (Fin.cast hdim_blk1_u (polyIdx (extendLast (b - 1)) i u)))) := by
                dsimp only [emb1_fn]; rw [dif_neg hd2, dif_pos rfl]
              rw [hemb_u]
              dsimp only [incU, LinearMap.coe_mk, AddHom.coe_mk]
              rcases hcol : finSumFinEquiv.symm (Fin.cast hdim_u_tgt col) with r | j
              · dsimp only; rw [Pi.single_eq_of_ne]
                intro h
                have h1 := congrArg (finSumFinEquiv.symm ∘ Fin.cast hdim_u_tgt) h
                simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply] at h1
                rw [h1] at hcol; cases hcol
              · dsimp only; rw [Pi.single_apply, Pi.single_apply]
                have hiff : Fin.cast hdim_blk1_u.symm j = polyIdx (extendLast (b - 1)) i u ↔
                    col = Fin.cast hdim_u_tgt.symm (finSumFinEquiv (.inr (Fin.cast hdim_blk1_u
                      (polyIdx (extendLast (b - 1)) i u)))) := by
                  have hc_eq : col = Fin.cast hdim_u_tgt.symm (finSumFinEquiv (.inr j)) := by
                    have := congrArg (Fin.cast hdim_u_tgt.symm ∘ finSumFinEquiv) hcol
                    simpa using this
                  rw [hc_eq]
                  constructor <;> intro h
                  · have h1 := congrArg (Fin.cast hdim_blk1_u) h
                    simp only [Fin.cast_cast, Fin.cast_eq_self] at h1
                    rw [h1]
                  · have h1 := congrArg (finSumFinEquiv.symm ∘ Fin.cast hdim_u_tgt) h
                    simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply] at h1
                    have h2 := Sum.inr.inj h1
                    ext; simpa using congrArg Fin.val h2
                exact if_congr hiff rfl rfl
            · have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h => hdu (Fin.ext h); dsimp [v]; omega)
              subst hdv; rw [hg1_v]
              change incV 1 (Pi.single (polyIdx (extendLast (b - 1)) i v) (1 : K) : (blocks 1).V v) col =
                (Pi.single (emb1_fn i v) (1 : K) : V v) col
              have hemb_v : emb1_fn i v = Fin.cast hdim_v_tgt.symm
                  (finSumFinEquiv (.inr (Fin.cast hdim_blk1_v (polyIdx (extendLast (b - 1)) i v)))) := by
                dsimp only [emb1_fn]; rw [dif_neg hd2, dif_neg huv.symm]
              rw [hemb_v]
              dsimp only [incV, LinearMap.coe_mk, AddHom.coe_mk]
              rcases hcol : finSumFinEquiv.symm (Fin.cast hdim_v_tgt col) with r | j
              · dsimp only; rw [Pi.single_eq_of_ne]
                intro h
                have h1 := congrArg (finSumFinEquiv.symm ∘ Fin.cast hdim_v_tgt) h
                simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply] at h1
                rw [h1] at hcol; cases hcol
              · dsimp only; rw [Pi.single_apply, Pi.single_apply]
                have hiff : Fin.cast hdim_blk1_v.symm j = polyIdx (extendLast (b - 1)) i v ↔
                    col = Fin.cast hdim_v_tgt.symm (finSumFinEquiv (.inr (Fin.cast hdim_blk1_v
                      (polyIdx (extendLast (b - 1)) i v)))) := by
                  have hc_eq : col = Fin.cast hdim_v_tgt.symm (finSumFinEquiv (.inr j)) := by
                    have := congrArg (Fin.cast hdim_v_tgt.symm ∘ finSumFinEquiv) hcol
                    simpa using this
                  rw [hc_eq]
                  constructor <;> intro h
                  · have h1 := congrArg (Fin.cast hdim_blk1_v) h
                    simp only [Fin.cast_cast, Fin.cast_eq_self] at h1
                    rw [h1]
                  · have h1 := congrArg (finSumFinEquiv.symm ∘ Fin.cast hdim_v_tgt) h
                    simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply] at h1
                    have h2 := Sum.inr.inj h1
                    ext; simpa using congrArg Fin.val h2
                exact if_congr hiff rfl rfl
        simp_rw [hterm1_each]
        rw [← Finset.sum_map Finset.univ emb1
          (fun idx => tprod K (fun d => (Pi.single (idx d) (1 : K) : V d)))]
        rw [← Finset.sum_subset (s₁ := Finset.univ.map emb1) (Finset.subset_univ _)]
        · refine Finset.sum_congr rfl fun idx hidx => ?_
          obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hidx
          have hmem_c : (finSumFinEquiv.symm (Fin.cast hdim_u_tgt (emb1 i u))).isRight ∧
              (finSumFinEquiv.symm (Fin.cast hdim_v_tgt (emb1 i v))).isRight ∧
              ∑ d : Fin n, w d (emb1 i d) = 0 := by
            have hu_r : finSumFinEquiv.symm (Fin.cast hdim_u_tgt (emb1 i u)) =
                .inr (Fin.cast hdim_blk1_u (polyIdx (extendLast (b - 1)) i u)) := by
              change finSumFinEquiv.symm (Fin.cast hdim_u_tgt (if h : u.1 < n - 2 then _ else if hdu : u = u then _ else _)) = _
              rw [dif_neg (by dsimp [u]; omega), dif_pos rfl, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
            have hv_r : finSumFinEquiv.symm (Fin.cast hdim_v_tgt (emb1 i v)) =
                .inr (Fin.cast hdim_blk1_v (polyIdx (extendLast (b - 1)) i v)) := by
              change finSumFinEquiv.symm (Fin.cast hdim_v_tgt (if h : v.1 < n - 2 then _ else if hdu : v = u then _ else _)) = _
              rw [dif_neg (by dsimp [v]; omega), dif_neg huv.symm, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
            refine ⟨by rw [hu_r]; rfl, by rw [hv_r]; rfl, ?_⟩
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
              ← Finset.add_sum_erase (Finset.univ.erase u) _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
            have hrest : ∑ d ∈ (Finset.univ.erase u).erase v, w d (emb1 i d) = 0 :=
              Finset.sum_eq_zero fun d hd => by
                have hdv' : d ≠ v := Finset.ne_of_mem_erase hd
                have hdu' : d ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hd)
                exact concW_ne hn3 a_sh b hdu' hdv' (emb1 i d)
            rw [hrest, add_zero]
            dsimp only [w]; rw [concW_u, concW_v, hu_r, hv_r]; ring
          have hcoeff1 : coeffIso (emb1 i) = 1 := by
            have hu_r : finSumFinEquiv.symm (Fin.cast hdim_u_tgt (emb1 i u)) =
                .inr (Fin.cast hdim_blk1_u (polyIdx (extendLast (b - 1)) i u)) := by
              change finSumFinEquiv.symm (Fin.cast hdim_u_tgt (if h : u.1 < n - 2 then _ else if hdu : u = u then _ else _)) = _
              rw [dif_neg (by dsimp [u]; omega), dif_pos rfl, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
            have hv_r : finSumFinEquiv.symm (Fin.cast hdim_v_tgt (emb1 i v)) =
                .inr (Fin.cast hdim_blk1_v (polyIdx (extendLast (b - 1)) i v)) := by
              change finSumFinEquiv.symm (Fin.cast hdim_v_tgt (if h : v.1 < n - 2 then _ else if hdu : v = u then _ else _)) = _
              rw [dif_neg (by dsimp [v]; omega), dif_neg huv.symm, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
            dsimp only [coeffIso, concCoeffIso]; rw [hu_r, hv_r]; dsimp only
            rw [if_pos]
            have hv1 : ¬ v.1 < n - 1 := by dsimp [v]; omega
            have hu1 : u.1 < n - 1 := by dsimp [u]; omega
            simp only [Fin.val_cast, polyIdx, dif_neg hv1, dif_pos hu1]
            have hemb_sh : ∀ j : Fin (n - 2), (emb1 i ⟨j.1, by omega⟩).1 = (i ⟨j.1, by omega⟩).1 := fun j => by
              change (emb1_fn i ⟨j.1, by omega⟩).1 = (i ⟨j.1, by omega⟩).1
              dsimp only [emb1_fn]; rw [dif_pos j.2]; simp
            simp_rw [hemb_sh]
            have hn1 : (n - 2) + 1 = n - 1 := by omega
            let e : Fin ((n - 2) + 1) ≃ Fin (n - 1) := finCongr hn1
            rw [← e.sum_comp, Fin.sum_univ_castSucc, add_comm]
            congr 1
          rw [if_pos hmem_c, hcoeff1, one_smul]
        · intro idx _ hnot
          by_cases hcond : (finSumFinEquiv.symm (Fin.cast hdim_u_tgt (idx u))).isRight ∧
              (finSumFinEquiv.symm (Fin.cast hdim_v_tgt (idx v))).isRight ∧
              (∑ d : Fin n, w d (idx d) = 0)
          · rcases hcond with ⟨hu_r, hv_r, hw_z⟩
            rcases hu : finSumFinEquiv.symm (Fin.cast hdim_u_tgt (idx u)) with iu | ju
            · rw [hu] at hu_r; exact False.elim (Bool.false_ne_true hu_r)
            · rcases hv : finSumFinEquiv.symm (Fin.cast hdim_v_tgt (idx v)) with rv | jv
              · rw [hv] at hv_r; exact False.elim (Bool.false_ne_true hv_r)
              · dsimp only [coeffIso, concCoeffIso]; rw [hu, hv]; dsimp only
                by_cases heq : jv.1 = ju.1 + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1
                · exfalso; apply hnot
                  let i_pre : (j : Fin (n - 1)) → Fin (extendLast (b - 1) j) := fun j =>
                    if hj : j.1 < n - 2 then
                      Fin.cast (by simp only [extendLast, dif_pos hj] :
                          extendLast (b - 1) j = a_sh ⟨j.1, hj⟩).symm
                        (Fin.cast (by simp only [tgtDims, concTgtDims, dif_pos hj]) (idx ⟨j.1, by omega⟩))
                    else Fin.cast (by simp only [extendLast, dif_neg hj]; rfl) ju
                  have hi_sh : ∀ j : Fin (n - 2), (i_pre ⟨j.1, by omega⟩).1 = (idx ⟨j.1, by omega⟩).1 := fun j => by
                    dsimp only [i_pre]; rw [dif_pos j.2]; simp
                  have hi_last : (i_pre ⟨n - 2, by omega⟩).1 = ju.1 := by
                    dsimp only [i_pre]; rw [dif_neg (lt_irrefl _)]; simp
                  refine Finset.mem_map.mpr ⟨i_pre, Finset.mem_univ _, funext fun d => ?_⟩
                  ext
                  change (emb1_fn i_pre d).1 = (idx d).1
                  dsimp only [emb1_fn]
                  by_cases hd2 : d.1 < n - 2
                  · rw [dif_pos hd2]; simp only [i_pre, dif_pos hd2, Fin.val_cast]
                  · rw [dif_neg hd2]
                    by_cases hdu : d = u
                    · subst hdu; rw [dif_pos rfl]
                      have h1 := congrArg (Fin.cast hdim_u_tgt.symm ∘ finSumFinEquiv) hu
                      simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, Equiv.apply_symm_apply] at h1
                      rw [h1]
                      congr 1; congr 1; apply congrArg finSumFinEquiv; apply congrArg Sum.inr; ext
                      have hu1 : u.1 < n - 1 := by dsimp [u]; omega
                      simp only [Fin.val_cast, polyIdx, dif_pos hu1]
                      exact hi_last
                    · have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h => hdu (Fin.ext h); dsimp [v]; omega)
                      subst hdv; rw [dif_neg huv.symm]
                      have h1 := congrArg (Fin.cast hdim_v_tgt.symm ∘ finSumFinEquiv) hv
                      simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, Equiv.apply_symm_apply] at h1
                      rw [h1]
                      congr 1; congr 1; apply congrArg finSumFinEquiv; apply congrArg Sum.inr; ext
                      have hv1 : ¬ v.1 < n - 1 := by dsimp [v]; omega
                      simp only [Fin.val_cast, polyIdx, dif_neg hv1]
                      rw [heq]
                      have hn1 : (n - 2) + 1 = n - 1 := by omega
                      let e : Fin ((n - 2) + 1) ≃ Fin (n - 1) := finCongr hn1
                      rw [← e.sum_comp, Fin.sum_univ_castSucc, add_comm]
                      rw [show (i_pre (e (Fin.last (n - 2)))).1 = ju.1 from hi_last]
                      congr 1
                      exact Finset.sum_congr rfl fun j _ => hi_sh j
                · rw [if_neg heq, zero_smul]; split_ifs <;> rfl
          · rw [if_neg hcond]
      rw [hterm0, hterm1, ← Finset.sum_add_distrib]
      change (∑ idx : (∀ d : Fin n, Fin (tgtDims d)),
          if ∑ d : Fin n, w d (idx d) = 0 then
            coeffIso idx • tprod K (fun d => (Pi.single (idx d) (1 : K) : V d))
          else 0) = _
      symm
      refine Finset.sum_congr rfl fun idx _ => ?_
      have hsum_w : ∑ d : Fin n, w d (idx d) = w u (idx u) + w v (idx v) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
          ← Finset.add_sum_erase (Finset.univ.erase u) _
            (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
        have hrest : ∑ d ∈ (Finset.univ.erase u).erase v, w d (idx d) = 0 :=
          Finset.sum_eq_zero fun d hd => by
            have hdv' : d ≠ v := Finset.ne_of_mem_erase hd
            have hdu' : d ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hd)
            exact concW_ne hn3 a_sh b hdu' hdv' (idx d)
        rw [hrest, add_zero]
      by_cases hw0 : ∑ d : Fin n, w d (idx d) = 0
      · have hw_uv : w u (idx u) + w v (idx v) = 0 := hsum_w ▸ hw0
        dsimp only [w] at hw_uv
        rw [concW_u, concW_v] at hw_uv
        rcases hu : finSumFinEquiv.symm (Fin.cast hdim_u_tgt (idx u)) with i | j <;>
          rcases hv : finSumFinEquiv.symm (Fin.cast hdim_v_tgt (idx v)) with r | r
        · simp [hw0]
        · simp [hu, hv] at hw_uv
        · simp [hu, hv] at hw_uv
        · simp [hw0]
      · simp [hw0]
  exact ⟨A_tgt, halign_A, hdeg_tgt_src⟩

theorem lem_concavity {K : Type u} [Field K] {n : ℕ} (hn : 1 < n) (hn3 : 3 ≤ n)
    (φ : Spec K n hn) :
    ∀ (j : Fin (n - 1)) (a : Fin (n - 1) → ℕ), (∀ i, 0 < a i) → ∀ b : ℕ, 2 ≤ b →
      profile φ (Function.update a j (b + 1)) + profile φ (Function.update a j (b - 1)) ≤
        2 * profile φ (Function.update a j b) := by
  intro j a ha b hb
  obtain ⟨hpos_prof, hsym_prof, _, _⟩ := lem_profile_basic hn hn3 φ
  let j_last : Fin (n - 1) := ⟨n - 2, by omega⟩
  let σ : Equiv.Perm (Fin (n - 1)) := Equiv.swap j j_last
  let a' : Fin (n - 1) → ℕ := (Function.update a j b) ∘ σ
  let a_sh : Fin (n - 2) → ℕ := fun i => a' ⟨i.1, by omega⟩
  have ha_sh : ∀ i, 0 < a_sh i := fun i => by
    dsimp [a_sh, a']
    by_cases h : σ ⟨i.1, by omega⟩ = j
    · rw [h, Function.update_self]; omega
    · rw [Function.update_of_ne h]; exact ha _
  let extendLast (x : ℕ) : Fin (n - 1) → ℕ :=
    fun k => if hk : k.1 < n - 2 then a_sh ⟨k.1, hk⟩ else x
  have hext : ∀ x : ℕ, 0 < x → ∀ k, 0 < extendLast x k := fun x hx k => by
    dsimp [extendLast]; split_ifs with hk
    · exact ha_sh ⟨k.1, hk⟩
    · exact hx
  have hupd_eq : ∀ x : ℕ, extendLast x = (Function.update a j x) ∘ σ := fun x => by
    funext k
    dsimp [extendLast, a_sh, a', Function.comp_apply]
    by_cases hk : k.1 < n - 2
    · rw [if_pos hk]
      have hk_ne : k ≠ j_last := fun h => by
        have hv := congrArg Fin.val h; dsimp [j_last] at hv; omega
      have hσk_ne : σ k ≠ j :=
        fun h => hk_ne (σ.injective (h.trans (Equiv.swap_apply_right j j_last).symm))
      rw [Function.update_of_ne hσk_ne, Function.update_of_ne hσk_ne]
    · rw [if_neg hk]
      have hk_eq : k = j_last := Fin.ext (by have := k.2; dsimp [j_last]; omega)
      subst hk_eq
      dsimp [σ]
      rw [Equiv.swap_apply_right, Function.update_self]
  set A_val := profile φ (extendLast (b + 1))
  set B_val := profile φ (extendLast (b - 1))
  have hA_pos : 0 < A_val := hpos_prof _ (hext (b + 1) (by omega))
  have hB_pos : 0 < B_val := hpos_prof _ (hext (b - 1) (by omega))
  set θ₀ : ℝ := A_val / (A_val + B_val)
  let θ : Fin 2 → ℝ := ![θ₀, 1 - θ₀]
  have hθ_nn : ∀ i : Fin 2, 0 ≤ θ i := fun i => by
    fin_cases i
    · dsimp [θ, θ₀]; positivity
    · dsimp [θ, θ₀]
      have : A_val ≤ A_val + B_val := by linarith
      linarith [(div_le_one (by linarith : 0 < A_val + B_val)).mpr this]
  have hθ_sum : ∑ i : Fin 2, θ i = 1 := by simp [Fin.sum_univ_two, θ]
  obtain ⟨A_tgt, halign_A, hdeg⟩ := lem_concavity_degeneration (K := K) hn3 a_sh ha_sh hb
  let u : Fin n := ⟨n - 2, by omega⟩
  let v : Fin n := ⟨n - 1, by omega⟩
  have huv : u ≠ v := fun h => by
    have := congrArg Fin.val h; dsimp [u, v] at this; omega
  let blocks : Fin 2 → TensorObj K n :=
    ![polyMulTensor K n (extendLast (b + 1)), polyMulTensor K n (extendLast (b - 1))]
  have hblocks_nz : ∀ i : Fin 2, (blocks i).t ≠ 0 := fun i => by
    fin_cases i
    · exact polyMulTensor_ne_zero hn _ (hext (b + 1) (by omega))
    · exact polyMulTensor_ne_zero hn _ (hext (b - 1) (by omega))
  have hper_π : ∀ π : Equiv.Perm (Fin n),
      Real.exp (specWeight (permuteSpectralPoint φ π) u v * ∑ i, Real.negMulLog (θ i)) *
        (permuteSpectralPoint φ π (TensorQ.toQ (polyMulTensor K n (extendLast (b + 1))))) ^ θ₀ *
        (permuteSpectralPoint φ π (TensorQ.toQ (polyMulTensor K n (extendLast (b - 1))))) ^ (1 - θ₀) ≤
      (2 : ℝ) ^ specWeight (permuteSpectralPoint φ π) u v *
        permuteSpectralPoint φ π (TensorQ.toQ (polyMulTensor K n (extendLast b))) := fun π => by
    have hent := GTCP35.corollary_3_5 hn (by omega : 1 ≤ 2) A_tgt blocks halign_A hblocks_nz
      (permuteSpectralPoint φ π) θ hθ_nn hθ_sum
    rw [Fin.prod_univ_two] at hent
    have h1 := GTCP34Sol.degenerates_spec_le hn hdeg (permuteSpectralPoint φ π)
    rw [TensorQ.toQ_kron, map_mul,
      spec_edgeTensor_pow hn (permuteSpectralPoint φ π) huv (by norm_num : 0 < 2)] at h1
    push_cast at h1
    rw [mul_comm _ ((2 : ℝ) ^ _)] at h1
    simpa [blocks, θ, mul_assoc] using hent.trans h1
  have ht_pos : 0 < tPhi φ := tPhi_pos hn hn3 φ
  have hnf_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  set inv_nt : ℝ := 1 / ((n.factorial : ℝ) * tPhi φ)
  have hinv_pos : 0 < inv_nt := by dsimp [inv_nt]; positivity
  have hprod_le :
      (∏ π : Equiv.Perm (Fin n),
        Real.exp (specWeight (permuteSpectralPoint φ π) u v * ∑ i, Real.negMulLog (θ i)) *
          (permuteSpectralPoint φ π (TensorQ.toQ (polyMulTensor K n (extendLast (b + 1))))) ^ θ₀ *
          (permuteSpectralPoint φ π (TensorQ.toQ (polyMulTensor K n (extendLast (b - 1))))) ^ (1 - θ₀)) ^ inv_nt ≤
      (∏ π : Equiv.Perm (Fin n),
        (2 : ℝ) ^ specWeight (permuteSpectralPoint φ π) u v *
          permuteSpectralPoint φ π (TensorQ.toQ (polyMulTensor K n (extendLast b)))) ^ inv_nt := by
    refine Real.rpow_le_rpow (Finset.prod_nonneg fun π _ => ?_)
      (Finset.prod_le_prod (fun π _ => ?_) (fun π _ => hper_π π)) hinv_pos.le
    · refine mul_nonneg (mul_nonneg (Real.exp_nonneg _)
        (Real.rpow_nonneg (MME.AsymptoticSpectrumPoint.nonneg _ _) _))
        (Real.rpow_nonneg (MME.AsymptoticSpectrumPoint.nonneg _ _) _)
    · refine mul_nonneg (mul_nonneg (Real.exp_nonneg _)
        (Real.rpow_nonneg (MME.AsymptoticSpectrumPoint.nonneg _ _) _))
        (Real.rpow_nonneg (MME.AsymptoticSpectrumPoint.nonneg _ _) _)
  have hRHS_eq :
      (∏ π : Equiv.Perm (Fin n),
        (2 : ℝ) ^ specWeight (permuteSpectralPoint φ π) u v *
          permuteSpectralPoint φ π (TensorQ.toQ (polyMulTensor K n (extendLast b)))) ^ inv_nt =
      2 * profile φ (extendLast b) := by
    rw [Finset.prod_mul_distrib,
      Real.mul_rpow (Finset.prod_nonneg fun _ _ => by positivity)
        (Finset.prod_nonneg fun π _ => MME.AsymptoticSpectrumPoint.nonneg _ _),
      ← Real.rpow_sum_of_pos zero_lt_two, sum_perm_specWeight hn hn3 φ huv,
      ← Real.rpow_mul zero_le_two, mul_one_div_cancel (mul_pos hnf_pos ht_pos).ne', Real.rpow_one]
    rfl
  have hLHS_eq :
      (∏ π : Equiv.Perm (Fin n),
        Real.exp (specWeight (permuteSpectralPoint φ π) u v * ∑ i, Real.negMulLog (θ i)) *
          (permuteSpectralPoint φ π (TensorQ.toQ (polyMulTensor K n (extendLast (b + 1))))) ^ θ₀ *
          (permuteSpectralPoint φ π (TensorQ.toQ (polyMulTensor K n (extendLast (b - 1))))) ^ (1 - θ₀)) ^ inv_nt =
      Real.exp (∑ i, Real.negMulLog (θ i)) * A_val ^ θ₀ * B_val ^ (1 - θ₀) := by
    have hrpow_nn : ∀ t : ℝ, ∀ u_t : TensorQ K n,
        0 ≤ ∏ π : Equiv.Perm (Fin n), (permuteSpectralPoint φ π u_t) ^ t :=
      fun t u_t => Finset.prod_nonneg fun π _ =>
        Real.rpow_nonneg (MME.AsymptoticSpectrumPoint.nonneg _ _) t
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Real.mul_rpow (mul_nonneg (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _) (hrpow_nn _ _))
        (hrpow_nn _ _),
      Real.mul_rpow (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _) (hrpow_nn _ _),
      ← Real.exp_sum, ← Finset.sum_mul, sum_perm_specWeight hn hn3 φ huv, ← Real.exp_mul,
      Real.finsetProd_rpow Finset.univ _
        (fun π _ => MME.AsymptoticSpectrumPoint.nonneg _ _) _,
      Real.finsetProd_rpow Finset.univ _
        (fun π _ => MME.AsymptoticSpectrumPoint.nonneg _ _) _,
      ← Real.rpow_mul (Finset.prod_nonneg fun π _ => MME.AsymptoticSpectrumPoint.nonneg _ _),
      ← Real.rpow_mul (Finset.prod_nonneg fun π _ => MME.AsymptoticSpectrumPoint.nonneg _ _),
      mul_comm θ₀ inv_nt, mul_comm (1 - θ₀) inv_nt,
      Real.rpow_mul (Finset.prod_nonneg fun π _ => MME.AsymptoticSpectrumPoint.nonneg _ _),
      Real.rpow_mul (Finset.prod_nonneg fun π _ => MME.AsymptoticSpectrumPoint.nonneg _ _)]
    have hexp_simp : (n.factorial : ℝ) * tPhi φ * (∑ i, Real.negMulLog (θ i)) * inv_nt =
        ∑ i, Real.negMulLog (θ i) := by
      dsimp [inv_nt]; field_simp [hnf_pos.ne', ht_pos.ne']
    rw [hexp_simp]
    rfl
  have hopt_θ : Real.exp (∑ i, Real.negMulLog (θ i)) * A_val ^ θ₀ * B_val ^ (1 - θ₀) =
      A_val + B_val := by
    have h1mθ : 1 - θ₀ = B_val / (A_val + B_val) := by
      dsimp [θ₀]; field_simp [(add_pos hA_pos hB_pos).ne']; ring
    have hθ_pos : 0 < θ₀ := div_pos hA_pos (add_pos hA_pos hB_pos)
    have h1mθ_pos : 0 < 1 - θ₀ := by rw [h1mθ]; exact div_pos hB_pos (add_pos hA_pos hB_pos)
    rw [Fin.sum_univ_two]
    dsimp [θ, Real.negMulLog]
    rw [Real.rpow_def_of_pos hA_pos, Real.rpow_def_of_pos hB_pos, ← Real.exp_add, ← Real.exp_add]
    have harg : -θ₀ * Real.log θ₀ + -(1 - θ₀) * Real.log (1 - θ₀) +
        Real.log A_val * θ₀ + Real.log B_val * (1 - θ₀) =
        Real.log (A_val + B_val) := by
      have hl1 : Real.log A_val - Real.log θ₀ = Real.log (A_val + B_val) := by
        dsimp [θ₀]; rw [Real.log_div hA_pos.ne' (add_pos hA_pos hB_pos).ne']; ring
      have hl2 : Real.log B_val - Real.log (1 - θ₀) = Real.log (A_val + B_val) := by
        rw [h1mθ, Real.log_div hB_pos.ne' (add_pos hA_pos hB_pos).ne']; ring
      calc -θ₀ * Real.log θ₀ + -(1 - θ₀) * Real.log (1 - θ₀) +
            Real.log A_val * θ₀ + Real.log B_val * (1 - θ₀)
          = θ₀ * (Real.log A_val - Real.log θ₀) +
              (1 - θ₀) * (Real.log B_val - Real.log (1 - θ₀)) := by ring
        _ = θ₀ * Real.log (A_val + B_val) + (1 - θ₀) * Real.log (A_val + B_val) := by
            rw [hl1, hl2]
        _ = Real.log (A_val + B_val) := by ring
    rw [harg, Real.exp_log (add_pos hA_pos hB_pos)]
  rw [hLHS_eq, hopt_θ, hRHS_eq] at hprod_le
  have hsym_x : ∀ x : ℕ, 0 < x →
      profile φ (extendLast x) = profile φ (Function.update a j x) := fun x hx => by
    rw [hupd_eq x]
    exact hsym_prof σ (Function.update a j x) fun k => by
      by_cases hk : k = j
      · subst hk; rw [Function.update_self]; exact hx
      · rw [Function.update_of_ne hk]; exact ha k
  dsimp only [A_val, B_val] at hprod_le
  rw [hsym_x (b + 1) (by omega), hsym_x (b - 1) (by omega), hsym_x b (by omega)] at hprod_le
  exact hprod_le

end GTCP45
namespace GTCP48

open MME GraphTensorCP GTCP4Base

/-! ### 6. Shifted Tripling (`lemma_4_7`, `lemma_4_8`) -/

def triplingExtendLast {n : ℕ} (a_sh : Fin (n - 2) → ℕ) (x : ℕ) (j : Fin (n - 1)) : ℕ :=
  if hj : j.1 < n - 2 then a_sh ⟨j.1, hj⟩ else x

def middlePolyDims {n : ℕ} (_hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ) (h : ℕ) (d : Fin n) : ℕ :=
  if hd : d.1 < n - 2 then a_sh ⟨d.1, hd⟩
  else if d.1 = n - 2 then h + ∑ j : Fin (n - 2), (a_sh j - 1)
  else h

def middlePolyPred {n : ℕ} (hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ) {h : ℕ}
    (idx : ∀ d : Fin n, Fin (middlePolyDims hn3 a_sh h d)) : Prop :=
  (idx ⟨n - 2, by omega⟩).1 + (∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1) =
    (∑ j : Fin (n - 2), (a_sh j - 1)) + (idx ⟨n - 1, by omega⟩).1

instance {n : ℕ} (hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ) {h : ℕ}
    (idx : ∀ d : Fin n, Fin (middlePolyDims hn3 a_sh h d)) :
    Decidable (middlePolyPred hn3 a_sh idx) :=
  inferInstanceAs (Decidable (_ = _))

noncomputable def middlePolyBlockObj (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (h : ℕ) : TensorObj K n where
  V d := Fin (middlePolyDims hn3 a_sh h d) → K
  t := ∑ idx : (∀ d : Fin n, Fin (middlePolyDims hn3 a_sh h d)),
    if middlePolyPred hn3 a_sh idx then
      tprod K (fun d => (Pi.single (idx d) (1 : K) : Fin (middlePolyDims hn3 a_sh h d) → K))
    else 0

private lemma middlePolyBlockObj_ne_zero {K : Type u} [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (ha_sh : ∀ j, 0 < a_sh j) {h : ℕ} (hh : 0 < h) :
    (middlePolyBlockObj K hn3 a_sh h).t ≠ 0 := by
  let S_deg : ℕ := ∑ j : Fin (n - 2), (a_sh j - 1)
  let b : ∀ d : Fin n, Module.Basis (Fin (middlePolyDims hn3 a_sh h d)) K
      ((middlePolyBlockObj K hn3 a_sh h).V d) :=
    fun d => Pi.basisFun K (Fin (middlePolyDims hn3 a_sh h d))
  let B := Basis.piTensorProduct b
  let idx₀ : ∀ d : Fin n, Fin (middlePolyDims hn3 a_sh h d) := fun d =>
    if hd : d.1 < n - 2 then ⟨0, by dsimp [middlePolyDims]; rw [dif_pos hd]; exact ha_sh ⟨d.1, hd⟩⟩
    else if hd2 : d.1 = n - 2 then
      ⟨S_deg, by dsimp [middlePolyDims]; rw [dif_neg hd, if_pos hd2]; dsimp [S_deg]; omega⟩
    else ⟨0, by dsimp [middlePolyDims]; rw [dif_neg hd, if_neg hd2]; exact hh⟩
  have hpred₀ : middlePolyPred hn3 a_sh idx₀ := by
    dsimp only [middlePolyPred]
    have hnot : ¬ (n - 2) < n - 2 := lt_irrefl _
    have hu : (idx₀ ⟨n - 2, by omega⟩).1 = S_deg := by
      dsimp only [idx₀]; rw [dif_neg hnot, dif_pos rfl]
    have hv : (idx₀ ⟨n - 1, by omega⟩).1 = 0 := by
      have h1 : ¬ (n - 1) < n - 2 := by omega
      have h2 : n - 1 ≠ n - 2 := by omega
      dsimp only [idx₀]; rw [dif_neg h1, dif_neg h2]
    have hsh : ∑ j : Fin (n - 2), (idx₀ ⟨j.1, by omega⟩).1 = 0 :=
      Finset.sum_eq_zero fun j _ => by dsimp only [idx₀]; rw [dif_pos j.2]
    rw [hu, hv, hsh, add_zero]
  intro h0
  have hrep : B.repr (middlePolyBlockObj K hn3 a_sh h).t idx₀ = 0 := by
    rw [h0, map_zero, Finsupp.zero_apply]
  have hsum : B.repr (middlePolyBlockObj K hn3 a_sh h).t idx₀ = 1 := by
    change B.repr (∑ idx : (∀ d : Fin n, Fin (middlePolyDims hn3 a_sh h d)),
        if middlePolyPred hn3 a_sh idx then
          tprod K (fun d => (Pi.single (idx d) (1 : K) : Fin (middlePolyDims hn3 a_sh h d) → K))
        else 0) idx₀ = 1
    rw [map_sum, Finsupp.finsetSum_apply]
    have hterm : ∀ idx : (∀ d : Fin n, Fin (middlePolyDims hn3 a_sh h d)),
        B.repr (if middlePolyPred hn3 a_sh idx then
            tprod K (fun d => (Pi.single (idx d) (1 : K) : Fin (middlePolyDims hn3 a_sh h d) → K))
          else 0) idx₀ = if idx = idx₀ then 1 else 0 := fun idx => by
      by_cases hp : middlePolyPred hn3 a_sh idx
      · rw [if_pos hp]
        erw [Basis.piTensorProduct_repr_tprod_apply]
        have hfac : ∀ d : Fin n,
            (b d).repr (Pi.single (idx d) (1 : K) : Fin (middlePolyDims hn3 a_sh h d) → K) (idx₀ d) =
              if idx d = idx₀ d then 1 else 0 := fun d => by
          dsimp [b]
          erw [Pi.basisFun_repr, Pi.single_apply]
          exact if_congr eq_comm rfl rfl
        simp_rw [hfac]
        by_cases h_eq : idx = idx₀
        · subst h_eq; simp
        · rw [if_neg h_eq]
          have hex : ∃ d : Fin n, idx d ≠ idx₀ d := by
            by_contra hall; push Not at hall; exact h_eq (funext hall)
          obtain ⟨d, hd⟩ := hex
          refine Finset.prod_eq_zero (Finset.mem_univ d) ?_
          rw [if_neg hd]
      · rw [if_neg hp, map_zero, Finsupp.zero_apply]
        have hne : idx ≠ idx₀ := fun h_eq => hp (h_eq ▸ hpred₀)
        rw [if_neg hne]
    simp_rw [hterm]
    simp
  rw [hrep] at hsum
  exact zero_ne_one hsum

private lemma tripling_out_dim {n : ℕ} (hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ)
    {x : ℕ} (hx : 0 < x) :
    1 + ∑ j : Fin (n - 1), (triplingExtendLast a_sh x j - 1) =
      (∑ j : Fin (n - 2), (a_sh j - 1)) + x := by
  dsimp [triplingExtendLast]
  have hn1 : (n - 2) + 1 = n - 1 := by omega
  let e : Fin ((n - 2) + 1) ≃ Fin (n - 1) := finCongr hn1
  rw [← e.sum_comp, Fin.sum_univ_castSucc]
  have h1 : ∑ j : Fin (n - 2),
      ((if hj : (e j.castSucc).1 < n - 2 then a_sh ⟨(e j.castSucc).1, hj⟩ else x) - 1) =
      ∑ j : Fin (n - 2), (a_sh j - 1) :=
    Finset.sum_congr rfl fun j _ => by simp [e, j.2]
  have h2 : (if hj : (e (Fin.last (n - 2))).1 < n - 2 then
      a_sh ⟨(e (Fin.last (n - 2))).1, hj⟩ else x) - 1 = x - 1 := by simp [e]
  rw [h1, h2]; omega

private lemma middlePolyBlockObj_isomorphic {K : Type u} [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) {h : ℕ} (hh : 0 < h) :
    let u : Fin n := ⟨n - 2, by omega⟩
    let v : Fin n := ⟨n - 1, by omega⟩
    TensorObj.Isomorphic (middlePolyBlockObj K hn3 a_sh h)
      (TensorObj.permObj (Equiv.swap u v) (polyMulTensor K n (triplingExtendLast a_sh h))) := by
  intro u v
  have huv : u ≠ v := fun heq => by
    have := congrArg Fin.val heq; dsimp [u, v] at this; omega
  let S_deg : ℕ := ∑ j : Fin (n - 2), (a_sh j - 1)
  let B := middlePolyBlockObj K hn3 a_sh h
  let C := polyMulTensor K n (triplingExtendLast a_sh h)
  let P := TensorObj.permObj (Equiv.swap u v) C
  have hdim_eq : ∀ d : Fin n,
      middlePolyDims hn3 a_sh h d = polyDims (triplingExtendLast a_sh h) ((Equiv.swap u v).symm d) :=
    fun d => by
      rw [Equiv.symm_swap]
      by_cases hd : d.1 < n - 2
      · have hdu : d ≠ u := fun heq => by have := congrArg Fin.val heq; dsimp [u] at this; omega
        have hdv : d ≠ v := fun heq => by have := congrArg Fin.val heq; dsimp [v] at this; omega
        rw [Equiv.swap_apply_of_ne_of_ne hdu hdv]
        have hd1 : d.1 < n - 1 := by omega
        dsimp only [middlePolyDims, polyDims, triplingExtendLast]
        rw [dif_pos hd, dif_pos hd1, dif_pos hd]
      · by_cases hdu : d = u
        · subst hdu; rw [Equiv.swap_apply_left]
          have hu2 : ¬ u.1 < n - 2 := by dsimp [u]; omega
          have hv1 : ¬ v.1 < n - 1 := by dsimp [v]; omega
          dsimp only [middlePolyDims, polyDims]
          rw [dif_neg hu2, if_pos (by dsimp [u]), dif_neg hv1, tripling_out_dim hn3 a_sh hh, add_comm]
        · have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun heq => hdu (Fin.ext heq); dsimp [v]; omega)
          subst hdv; rw [Equiv.swap_apply_right]
          have hv2 : ¬ v.1 < n - 2 := by dsimp [v]; omega
          have hvu : v.1 ≠ n - 2 := by dsimp [v]; omega
          have hu1 : u.1 < n - 1 := by dsimp [u]; omega
          have hu2 : ¬ u.1 < n - 2 := by dsimp [u]; omega
          dsimp only [middlePolyDims, polyDims, triplingExtendLast]
          rw [dif_neg hv2, if_neg hvu, dif_pos hu1, dif_neg hu2]
  let fwd : ∀ d : Fin n, B.V d →ₗ[K] P.V d := fun d =>
    if hd : d.1 < n - 2 then
      { toFun := fun g x => g (Fin.cast (hdim_eq d).symm (Fin.rev x))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    else
      { toFun := fun g x => g (Fin.cast (hdim_eq d).symm x)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  let bwd : ∀ d : Fin n, P.V d →ₗ[K] B.V d := fun d =>
    if hd : d.1 < n - 2 then
      { toFun := fun g x => g (Fin.cast (hdim_eq d) (Fin.rev x))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    else
      { toFun := fun g x => g (Fin.cast (hdim_eq d) x)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hcomp_id : ∀ d : Fin n, (bwd d).comp (fwd d) = LinearMap.id := fun d => by
    apply LinearMap.ext; intro g; funext x
    by_cases hd : d.1 < n - 2
    · dsimp only [LinearMap.comp_apply, LinearMap.id_apply, bwd, fwd]
      rw [dif_pos hd, dif_pos hd]
      change g (Fin.cast (hdim_eq d).symm (Fin.rev (Fin.cast (hdim_eq d) (Fin.rev x)))) = g x
      congr 1; ext
      simp only [Fin.val_cast, Fin.val_rev]
      have hx := x.2
      have hdeq : middlePolyDims hn3 a_sh h d = polyDims (triplingExtendLast a_sh h) ((Equiv.swap u v).symm d) :=
        hdim_eq d
      omega
    · dsimp only [LinearMap.comp_apply, LinearMap.id_apply, bwd, fwd]
      rw [dif_neg hd, dif_neg hd]
      change g (Fin.cast (hdim_eq d).symm (Fin.cast (hdim_eq d) x)) = g x
      rw [Fin.cast_cast, Fin.cast_eq_self]
  have hcomp_id' : ∀ d : Fin n, (fwd d).comp (bwd d) = LinearMap.id := fun d => by
    apply LinearMap.ext; intro g; funext x
    by_cases hd : d.1 < n - 2
    · dsimp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, bwd]
      rw [dif_pos hd, dif_pos hd]
      change g (Fin.cast (hdim_eq d) (Fin.rev (Fin.cast (hdim_eq d).symm (Fin.rev x)))) = g x
      congr 1; ext
      simp only [Fin.val_cast, Fin.val_rev]
      have hx := x.2
      have hdeq : middlePolyDims hn3 a_sh h d = polyDims (triplingExtendLast a_sh h) ((Equiv.swap u v).symm d) :=
        hdim_eq d
      omega
    · dsimp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, bwd]
      rw [dif_neg hd, dif_neg hd]
      change g (Fin.cast (hdim_eq d) (Fin.cast (hdim_eq d).symm x)) = g x
      rw [Fin.cast_cast, Fin.cast_eq_self]
  have hfwd_t : PiTensorProduct.map fwd B.t = P.t := by
    let mapIdxFun : ((j : Fin (n - 1)) → Fin (triplingExtendLast a_sh h j)) →
        (∀ d : Fin n, Fin (middlePolyDims hn3 a_sh h d)) := fun i d =>
      if hd : d.1 < n - 2 then
        Fin.cast (by dsimp only [middlePolyDims]; rw [dif_pos hd] :
            a_sh ⟨d.1, hd⟩ = middlePolyDims hn3 a_sh h d)
          (Fin.rev (Fin.cast (by dsimp only [triplingExtendLast]; rw [dif_pos hd]) (i ⟨d.1, by omega⟩)))
      else if hd2 : d.1 = n - 2 then
        Fin.cast (by dsimp only [middlePolyDims]; rw [dif_neg hd, if_pos hd2] :
            h + S_deg = middlePolyDims hn3 a_sh h d)
          ⟨∑ j : Fin (n - 1), (i j).1, by
            have hlt := (polyIdx (triplingExtendLast a_sh h) i v).2
            dsimp only [polyIdx] at hlt
            have hv1 : ¬ v.1 < n - 1 := by dsimp [v]; omega
            rw [dif_neg hv1] at hlt
            have hdv : polyDims (triplingExtendLast a_sh h) v = 1 + ∑ j : Fin (n - 1), (triplingExtendLast a_sh h j - 1) := by
              dsimp only [polyDims]; rw [dif_neg hv1]
            rw [tripling_out_dim hn3 a_sh hh] at hdv
            omega⟩
      else
        Fin.cast (by dsimp only [middlePolyDims]; rw [dif_neg hd, if_neg hd2] :
            h = middlePolyDims hn3 a_sh h d)
          (Fin.cast (by
            have hnot : ¬ (n - 2) < n - 2 := lt_irrefl _
            dsimp only [triplingExtendLast]; rw [dif_neg hnot]) (i ⟨n - 2, by omega⟩))
    let mapIdx : ((j : Fin (n - 1)) → Fin (triplingExtendLast a_sh h j)) ↪
        (∀ d : Fin n, Fin (middlePolyDims hn3 a_sh h d)) :=
      ⟨mapIdxFun, fun i₁ i₂ heq => by
         funext j; ext
         by_cases hj : j.1 < n - 2
         · have hval := congrArg Fin.val (congrFun heq ⟨j.1, by omega⟩)
           dsimp only [mapIdxFun] at hval
           simp only [dif_pos hj, Fin.val_cast, Fin.val_rev] at hval
           have hdim_j : triplingExtendLast a_sh h ⟨j.1, by omega⟩ = a_sh ⟨j.1, hj⟩ := by
             dsimp only [triplingExtendLast]; rw [dif_pos hj]
           have hsub : (⟨j.1, by omega⟩ : Fin (n - 1)) = j := Fin.ext rfl
           have hlt1 : (i₁ ⟨j.1, by omega⟩).1 < a_sh ⟨j.1, hj⟩ :=
             Nat.lt_of_lt_of_eq (i₁ ⟨j.1, by omega⟩).2 hdim_j
           have hlt2 : (i₂ ⟨j.1, by omega⟩).1 < a_sh ⟨j.1, hj⟩ :=
             Nat.lt_of_lt_of_eq (i₂ ⟨j.1, by omega⟩).2 hdim_j
           rw [hsub] at hlt1 hlt2 hval
           omega
         · have hjv : j.1 = n - 2 := by have := j.2; omega
           have hj_eq : (⟨n - 2, by omega⟩ : Fin (n - 1)) = j := Fin.ext hjv.symm
           have hval := congrArg Fin.val (congrFun heq v)
           dsimp only [mapIdxFun] at hval
           have hv2 : ¬ v.1 < n - 2 := by dsimp [v]; omega
           have hv3 : v.1 ≠ n - 2 := by dsimp [v]; omega
           simp only [dif_neg hv2, dif_neg hv3, Fin.val_cast] at hval
           rw [← hj_eq]
           exact hval⟩
    have hP_eq : P.t = ∑ i : ((j : Fin (n - 1)) → Fin (triplingExtendLast a_sh h j)),
        tprod K (s := P.V) (fun d => (Pi.single (polyIdx (triplingExtendLast a_sh h) i ((Equiv.swap u v).symm d)) (1 : K) : P.V d)) := by
      change PiTensorProduct.reindex K C.V (Equiv.swap u v)
          (∑ i : ((j : Fin (n - 1)) → Fin (triplingExtendLast a_sh h j)),
            tprod K (s := C.V) (fun d => (Pi.single (polyIdx (triplingExtendLast a_sh h) i d) (1 : K) : C.V d))) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      erw [PiTensorProduct.reindex_tprod]
    have hB_eq : B.t = ∑ i : ((j : Fin (n - 1)) → Fin (triplingExtendLast a_sh h j)),
        tprod K (s := B.V) (fun d => (Pi.single (mapIdx i d) (1 : K) : B.V d)) := by
      change (∑ idx : (∀ d : Fin n, Fin (middlePolyDims hn3 a_sh h d)),
          if middlePolyPred hn3 a_sh idx then
            tprod K (s := B.V) (fun d => (Pi.single (idx d) (1 : K) : B.V d))
          else 0) = _
      symm
      rw [← Finset.sum_map Finset.univ mapIdx
        (fun idx => tprod K (s := B.V) (fun d => (Pi.single (idx d) (1 : K) : B.V d)))]
      rw [← Finset.sum_subset (s₁ := Finset.univ.map mapIdx) (Finset.subset_univ _)]
      · refine Finset.sum_congr rfl fun idx hidx => ?_
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hidx
        have hpred : middlePolyPred hn3 a_sh (mapIdx i) := by
          change (mapIdxFun i ⟨n - 2, by omega⟩).1 + ∑ j : Fin (n - 2), (mapIdxFun i ⟨j.1, by omega⟩).1 =
            S_deg + (mapIdxFun i ⟨n - 1, by omega⟩).1
          have hmap_u : (mapIdxFun i ⟨n - 2, by omega⟩).1 = ∑ j : Fin (n - 1), (i j).1 := by
            dsimp only [mapIdxFun]
            have hnot : ¬ (n - 2) < n - 2 := lt_irrefl _
            rw [dif_neg hnot, dif_pos rfl]; rfl
          have hmap_v : (mapIdxFun i ⟨n - 1, by omega⟩).1 = (i ⟨n - 2, by omega⟩).1 := by
            dsimp only [mapIdxFun]
            have hv2 : ¬ (n - 1) < n - 2 := by omega
            have hv3 : n - 1 ≠ n - 2 := by omega
            rw [dif_neg hv2, dif_neg hv3]; rfl
          have hterm : ∀ j : Fin (n - 2),
              (mapIdxFun i ⟨j.1, by omega⟩).1 + (i ⟨j.1, by omega⟩).1 = a_sh j - 1 := fun j => by
            dsimp only [mapIdxFun]
            rw [dif_pos j.2]
            simp only [Fin.val_cast, Fin.val_rev]
            have heq_j : (⟨(⟨j.1, by omega⟩ : Fin n).1, j.2⟩ : Fin (n - 2)) = j := Fin.ext rfl
            have hlt : (i ⟨j.1, by omega⟩).1 < a_sh j :=
              Nat.lt_of_lt_of_eq (i ⟨j.1, by omega⟩).2 (by dsimp only [triplingExtendLast]; rw [dif_pos j.2])
            rw [heq_j]
            omega
          have hadd : (∑ j : Fin (n - 2), (mapIdxFun i ⟨j.1, by omega⟩).1) +
              (∑ j : Fin (n - 2), (i ⟨j.1, by omega⟩).1) = S_deg := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => hterm j
          have hsum_sh : ∑ j : Fin (n - 2), (mapIdxFun i ⟨j.1, by omega⟩).1 =
              S_deg - ∑ j : Fin (n - 2), (i ⟨j.1, by omega⟩).1 :=
            Nat.eq_sub_of_add_eq hadd
          have hsum_le : ∑ j : Fin (n - 2), (i ⟨j.1, by omega⟩).1 ≤ S_deg := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hlt : (i ⟨j.1, by omega⟩).1 < a_sh j :=
              Nat.lt_of_lt_of_eq (i ⟨j.1, by omega⟩).2 (by dsimp only [triplingExtendLast]; rw [dif_pos j.2])
            omega
          have hn1 : (n - 2) + 1 = n - 1 := by omega
          let e : Fin ((n - 2) + 1) ≃ Fin (n - 1) := finCongr hn1
          have hsum_i : ∑ j : Fin (n - 1), (i j).1 =
              (i ⟨n - 2, by omega⟩).1 + ∑ j : Fin (n - 2), (i ⟨j.1, by omega⟩).1 := by
            rw [← e.sum_comp, Fin.sum_univ_castSucc, add_comm]
            rfl
          rw [hmap_u, hmap_v, hsum_i, hsum_sh]
          dsimp [S_deg] at hsum_le ⊢
          omega
        rw [if_pos hpred]
      · intro idx _ hnot
        by_cases hpred : middlePolyPred hn3 a_sh idx
        · exfalso; apply hnot
          let i_pre : (j : Fin (n - 1)) → Fin (triplingExtendLast a_sh h j) := fun j =>
            if hj : j.1 < n - 2 then
              Fin.cast (by simp only [triplingExtendLast, dif_pos hj] :
                  triplingExtendLast a_sh h j = a_sh ⟨j.1, hj⟩).symm
                (Fin.rev (Fin.cast (by dsimp only [middlePolyDims]; rw [dif_pos hj]) (idx ⟨j.1, by omega⟩)))
            else
              Fin.cast (by simp only [triplingExtendLast, dif_neg hj] :
                  triplingExtendLast a_sh h j = h).symm
                (Fin.cast (by
                  have hv2 : ¬ (n - 1) < n - 2 := by omega
                  have hv3 : n - 1 ≠ n - 2 := by omega
                  dsimp only [middlePolyDims]; rw [dif_neg hv2, if_neg hv3]) (idx ⟨n - 1, by omega⟩))
          refine Finset.mem_map.mpr ⟨i_pre, Finset.mem_univ _, funext fun d => ?_⟩
          ext
          change (mapIdxFun i_pre d).1 = (idx d).1
          dsimp only [mapIdxFun]
          by_cases hd2 : d.1 < n - 2
          · rw [dif_pos hd2]
            simp only [Fin.val_cast, Fin.val_rev, i_pre, dif_pos hd2]
            have hsub_d : (⟨d.1, by omega⟩ : Fin n) = d := Fin.ext rfl
            have hlt : (idx d).1 < a_sh ⟨d.1, hd2⟩ :=
              Nat.lt_of_lt_of_eq (idx d).2 (by dsimp only [middlePolyDims]; rw [dif_pos hd2])
            rw [hsub_d]
            omega
          · by_cases hdu : d = u
            · subst hdu
              have hnot' : ¬ u.1 < n - 2 := by dsimp [u]; omega
              rw [dif_neg hnot', dif_pos rfl]
              simp only [Fin.val_cast]
              have hn1 : (n - 2) + 1 = n - 1 := by omega
              let e : Fin ((n - 2) + 1) ≃ Fin (n - 1) := finCongr hn1
              rw [← e.sum_comp, Fin.sum_univ_castSucc, add_comm]
              have hlast : (i_pre (e (Fin.last (n - 2)))).1 = (idx ⟨n - 1, by omega⟩).1 := by
                dsimp only [i_pre]; rw [dif_neg (by simp [e])]
                simp only [Fin.val_cast]
              have hsh : ∑ j : Fin (n - 2), (i_pre (e j.castSucc)).1 =
                  S_deg - ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1 := by
                have hterm : ∀ j : Fin (n - 2),
                    (i_pre (e j.castSucc)).1 + (idx ⟨j.1, by omega⟩).1 = a_sh j - 1 := fun j => by
                  dsimp only [i_pre]; rw [dif_pos (by simp [e, j.2])]
                  simp only [Fin.val_cast, Fin.val_rev]
                  have hlt : (idx ⟨j.1, by omega⟩).1 < a_sh j :=
                    Nat.lt_of_lt_of_eq (idx ⟨j.1, by omega⟩).2 (by dsimp only [middlePolyDims]; rw [dif_pos j.2])
                  have hsub : (⟨(e j.castSucc).1, (by simp [e, j.2] : (e j.castSucc).1 < n - 2)⟩ : Fin (n - 2)) = j := by
                    ext; simp [e]
                  rw [hsub]
                  have heidx : (⟨(e j.castSucc).1, (by omega : (e j.castSucc).1 < n)⟩ : Fin n) = ⟨j.1, by omega⟩ := by
                    ext; simp [e]
                  rw [heidx]
                  omega
                have hadd : (∑ j : Fin (n - 2), (i_pre (e j.castSucc)).1) +
                    (∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1) = S_deg := by
                  rw [← Finset.sum_add_distrib]
                  exact Finset.sum_congr rfl fun j _ => hterm j
                omega
              have hsum_le : ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1 ≤ S_deg := by
                refine Finset.sum_le_sum fun j _ => ?_
                have hlt : (idx ⟨j.1, by omega⟩).1 < a_sh j :=
                  Nat.lt_of_lt_of_eq (idx ⟨j.1, by omega⟩).2 (by dsimp only [middlePolyDims]; rw [dif_pos j.2])
                omega
              rw [hlast, hsh]
              dsimp only [middlePolyPred] at hpred
              dsimp [u, S_deg] at hpred hsum_le ⊢
              omega
            · have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun heq => hdu (Fin.ext heq); dsimp [v]; omega)
              subst hdv
              have hv2 : ¬ v.1 < n - 2 := by dsimp [v]; omega
              have hv3 : v.1 ≠ n - 2 := by dsimp [v]; omega
              rw [dif_neg hv2, dif_neg hv3]
              simp only [Fin.val_cast, i_pre, dif_neg (by omega : ¬ (n - 2) < n - 2), v]
        · rw [if_neg hpred]
    rw [hB_eq, hP_eq, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    erw [PiTensorProduct.map_tprod]
    congr 1; funext d; funext x
    by_cases hd : d.1 < n - 2
    · have hdu : d ≠ u := fun heq => by have := congrArg Fin.val heq; dsimp [u] at this; omega
      have hdv : d ≠ v := fun heq => by have := congrArg Fin.val heq; dsimp [v] at this; omega
      dsimp only [fwd]
      rw [dif_pos hd]
      change (Pi.single (mapIdx i d) (1 : K) : Fin (middlePolyDims hn3 a_sh h d) → K)
          (Fin.cast (hdim_eq d).symm (Fin.rev x)) =
        (Pi.single (polyIdx (triplingExtendLast a_sh h) i ((Equiv.swap u v).symm d)) (1 : K) :
          Fin (polyDims (triplingExtendLast a_sh h) ((Equiv.swap u v).symm d)) → K) x
      rw [Pi.single_apply, Pi.single_apply]
      have hiff : Fin.cast (hdim_eq d).symm (Fin.rev x) = mapIdx i d ↔
          x = polyIdx (triplingExtendLast a_sh h) i ((Equiv.swap u v).symm d) := by
        have hsw : (Equiv.swap u v).symm d = d := by
          rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hdu hdv]
        have hpoly : (polyIdx (triplingExtendLast a_sh h) i ((Equiv.swap u v).symm d)).1 =
            (i ⟨d.1, by omega⟩).1 := by
          rw [hsw]; dsimp only [polyIdx]; rw [dif_pos (by omega : d.1 < n - 1)]
        have hmap : (mapIdx i d).1 = a_sh ⟨d.1, hd⟩ - 1 - (i ⟨d.1, by omega⟩).1 := by
          change (mapIdxFun i d).1 = _
          dsimp only [mapIdxFun]
          rw [dif_pos hd]; simp only [Fin.val_cast, Fin.val_rev]
          have hlt2 : (i ⟨d.1, by omega⟩).1 < a_sh ⟨d.1, hd⟩ :=
            Nat.lt_of_lt_of_eq (i ⟨d.1, by omega⟩).2 (by dsimp only [triplingExtendLast]; rw [dif_pos hd])
          omega
        have hlen : polyDims (triplingExtendLast a_sh h) ((Equiv.swap u v).symm d) = a_sh ⟨d.1, hd⟩ := by
          rw [← hdim_eq d]; dsimp only [middlePolyDims]; rw [dif_pos hd]
        have hlt1 : x.1 < a_sh ⟨d.1, hd⟩ := Nat.lt_of_lt_of_eq x.2 hlen
        have hlt2 : (i ⟨d.1, by omega⟩).1 < a_sh ⟨d.1, hd⟩ :=
          Nat.lt_of_lt_of_eq (i ⟨d.1, by omega⟩).2 (by dsimp only [triplingExtendLast]; rw [dif_pos hd])
        have hrev : (Fin.cast (hdim_eq d).symm (Fin.rev x)).1 = a_sh ⟨d.1, hd⟩ - 1 - x.1 := by
          simp only [Fin.val_cast, Fin.val_rev]
          have hsub_eq : polyDims (triplingExtendLast a_sh h) ((Equiv.swap u v).symm d) - (x.1 + 1) =
              a_sh ⟨d.1, hd⟩ - (x.1 + 1) := congrArg (fun m => m - (x.1 + 1)) hlen
          omega
        constructor <;> intro h_eq <;> ext <;> have hv := congrArg Fin.val h_eq
        · rw [hrev, hmap] at hv; rw [hpoly]; omega
        · rw [hpoly] at hv; rw [hrev, hmap]; omega
      exact if_congr hiff rfl rfl
    · dsimp only [fwd]
      rw [dif_neg hd]
      change (Pi.single (mapIdx i d) (1 : K) : Fin (middlePolyDims hn3 a_sh h d) → K)
          (Fin.cast (hdim_eq d).symm x) =
        (Pi.single (polyIdx (triplingExtendLast a_sh h) i ((Equiv.swap u v).symm d)) (1 : K) :
          Fin (polyDims (triplingExtendLast a_sh h) ((Equiv.swap u v).symm d)) → K) x
      rw [Pi.single_apply, Pi.single_apply]
      have hiff : Fin.cast (hdim_eq d).symm x = mapIdx i d ↔
          x = polyIdx (triplingExtendLast a_sh h) i ((Equiv.swap u v).symm d) := by
        by_cases hdu : d = u
        · subst hdu
          have hsw : (Equiv.swap u v).symm u = v := by rw [Equiv.symm_swap, Equiv.swap_apply_left]
          have hpoly : (polyIdx (triplingExtendLast a_sh h) i ((Equiv.swap u v).symm u)).1 =
              ∑ j : Fin (n - 1), (i j).1 := by
            rw [hsw]; have hv1 : ¬ v.1 < n - 1 := by dsimp [v]; omega
            dsimp only [polyIdx]; rw [dif_neg hv1]
          have hmap : (mapIdx i u).1 = ∑ j : Fin (n - 1), (i j).1 := by
            change (mapIdxFun i u).1 = _
            dsimp only [mapIdxFun]
            rw [dif_neg hd, dif_pos rfl]; rfl
          constructor <;> intro h_eq <;> ext <;> have hv := congrArg Fin.val h_eq
          · simp only [Fin.val_cast, hmap] at hv; rw [hpoly]; exact hv
          · rw [hpoly] at hv; simp only [Fin.val_cast, hmap]; exact hv
        · have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun heq => hdu (Fin.ext heq); dsimp [v]; omega)
          subst hdv
          have hsw : (Equiv.swap u v).symm v = u := by rw [Equiv.symm_swap, Equiv.swap_apply_right]
          have hv3 : v.1 ≠ n - 2 := by dsimp [v]; omega
          have hu1 : u.1 < n - 1 := by dsimp [u]; omega
          have hpoly : (polyIdx (triplingExtendLast a_sh h) i ((Equiv.swap u v).symm v)).1 =
              (i ⟨n - 2, by omega⟩).1 := by
            rw [hsw]; dsimp only [polyIdx]; rw [dif_pos hu1]
          have hmap : (mapIdx i v).1 = (i ⟨n - 2, by omega⟩).1 := by
            change (mapIdxFun i v).1 = _
            dsimp only [mapIdxFun]
            rw [dif_neg hd, dif_neg hv3]; rfl
          constructor <;> intro h_eq <;> ext <;> have hv := congrArg Fin.val h_eq
          · simp only [Fin.val_cast, hmap] at hv; rw [hpoly]; exact hv
          · rw [hpoly] at hv; simp only [Fin.val_cast, hmap]; exact hv
      exact if_congr hiff rfl rfl
  have hbwd_t : PiTensorProduct.map bwd P.t = B.t := by
    rw [← hfwd_t, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    simp_rw [hcomp_id]
    rw [PiTensorProduct.map_id, LinearMap.id_apply]
  exact ⟨⟨bwd, hbwd_t⟩, ⟨fwd, hfwd_t⟩⟩

private def triplingW {n : ℕ} (hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ) (h : ℕ) :
    ∀ d : Fin n, Fin (polyDims (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))) d) → ℤ :=
  let u : Fin n := ⟨n - 2, by omega⟩
  let v : Fin n := ⟨n - 1, by omega⟩
  let S_deg : ℕ := ∑ j : Fin (n - 2), (a_sh j - 1)
  fun d x =>
    if d = u then (if h ≤ x.1 ∧ x.1 < 2 * h + S_deg then 1 else 0)
    else if d = v then (if h + S_deg ≤ x.1 ∧ x.1 < 2 * h + S_deg then -1 else 0)
    else 0

private lemma triplingW_ne {n : ℕ} (hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ) (h : ℕ)
    {d : Fin n} (hdu : d ≠ ⟨n - 2, by omega⟩) (hdv : d ≠ ⟨n - 1, by omega⟩)
    (x : Fin (polyDims (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))) d)) :
    triplingW hn3 a_sh h d x = 0 := by
  dsimp only [triplingW]; rw [if_neg hdu, if_neg hdv]

private lemma triplingW_u {n : ℕ} (hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ) (h : ℕ)
    (x : Fin (polyDims (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))) ⟨n - 2, by omega⟩)) :
    triplingW hn3 a_sh h ⟨n - 2, by omega⟩ x =
      if h ≤ x.1 ∧ x.1 < 2 * h + ∑ j : Fin (n - 2), (a_sh j - 1) then 1 else 0 := by
  dsimp only [triplingW]; rw [if_pos rfl]

private lemma triplingW_v {n : ℕ} (hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ) (h : ℕ)
    (x : Fin (polyDims (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))) ⟨n - 1, by omega⟩)) :
    triplingW hn3 a_sh h ⟨n - 1, by omega⟩ x =
      if h + ∑ j : Fin (n - 2), (a_sh j - 1) ≤ x.1 ∧ x.1 < 2 * h + ∑ j : Fin (n - 2), (a_sh j - 1) then -1 else 0 := by
  have huv : (⟨n - 2, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun heq => by
    simp only [Fin.mk.injEq] at heq; omega
  dsimp only [triplingW]; rw [if_neg huv.symm, if_pos rfl]

private abbrev triplingATgt (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (h : ℕ) : TensorObj K n :=
  let a_3h := triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))
  { V := fun d => Fin (polyDims a_3h d) → K
    t := ∑ idx : (∀ d : Fin n, Fin (polyDims a_3h d)),
      if ∑ d : Fin n, triplingW hn3 a_sh h d (idx d) = 0 then
        (if (idx ⟨n - 1, by omega⟩).1 =
            (idx ⟨n - 2, by omega⟩).1 + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1
         then (1 : K) else 0) •
          tprod K (fun d => (Pi.single (idx d) (1 : K) : Fin (polyDims a_3h d) → K))
      else 0 }

private lemma tripling_tgt_degenerates (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) {h : ℕ} (_hh : 0 < h) :
    let a_3h := triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))
    Degenerates (triplingATgt K hn3 a_sh h) (polyMulTensor K n a_3h) := by
  intro a_3h
  let u : Fin n := ⟨n - 2, by omega⟩
  let v : Fin n := ⟨n - 1, by omega⟩
  have huv : u ≠ v := fun heq => by simp only [u, v, Fin.mk.injEq] at heq; omega
  set S_deg : ℕ := ∑ j : Fin (n - 2), (a_sh j - 1)
  let coeff : (∀ d : Fin n, Fin (polyDims a_3h d)) → K := fun idx =>
    if (idx v).1 = (idx u).1 + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1 then 1 else 0
  have hmin : ∀ idx : (∀ d : Fin n, Fin (polyDims a_3h d)),
      coeff idx ≠ 0 → (0 : ℤ) ≤ ∑ d : Fin n, triplingW hn3 a_sh h d (idx d) := by
    intro idx hnz
    have hsum_w : ∑ d : Fin n, triplingW hn3 a_sh h d (idx d) =
        triplingW hn3 a_sh h u (idx u) + triplingW hn3 a_sh h v (idx v) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
        ← Finset.add_sum_erase (Finset.univ.erase u) _
          (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
      have hrest : ∑ d ∈ (Finset.univ.erase u).erase v, triplingW hn3 a_sh h d (idx d) = 0 :=
        Finset.sum_eq_zero fun d hd => by
          have hdv' : d ≠ v := Finset.ne_of_mem_erase hd
          have hdu' : d ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hd)
          exact triplingW_ne hn3 a_sh h hdu' hdv' (idx d)
      rw [hrest, add_zero]
    rw [hsum_w, triplingW_u, triplingW_v]
    have hv_eq : (idx v).1 = (idx u).1 + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1 := by
      dsimp only [coeff] at hnz
      by_contra hne; rw [if_neg hne] at hnz; exact hnz rfl
    have ht_le : (∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1) ≤ S_deg := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hj1 : j.1 < n - 1 := by omega
      have hdim : polyDims a_3h ⟨j.1, by omega⟩ = a_sh j := by
        dsimp [polyDims, a_3h, triplingExtendLast]; rw [dif_pos hj1, if_pos j.2]
      have hlt : (idx ⟨j.1, by omega⟩).1 < a_sh j := (idx ⟨j.1, by omega⟩).2.trans_eq hdim
      omega
    dsimp [S_deg] at ht_le ⊢
    by_cases hv_mid : h + S_deg ≤ (idx v).1 ∧ (idx v).1 < 2 * h + S_deg
    · have hu_mid : h ≤ (idx u).1 ∧ (idx u).1 < 2 * h + S_deg := ⟨by omega, by omega⟩
      rw [if_pos hu_mid, if_pos hv_mid]; norm_num
    · rw [if_neg hv_mid]; split_ifs <;> norm_num
  have hdeg := degenerates_of_weights coeff (triplingW hn3 a_sh h) hmin
  have hsrc_eq : (polyMulTensor K n a_3h).t = ∑ idx : (∀ d : Fin n, Fin (polyDims a_3h d)),
      coeff idx • tprod K (fun d => (Pi.single (idx d) (1 : K) : Fin (polyDims a_3h d) → K)) := by
    let emb : ((j : Fin (n - 1)) → Fin (a_3h j)) ↪ (∀ d : Fin n, Fin (polyDims a_3h d)) :=
      ⟨polyIdx a_3h, fun i₁ i₂ heq => by
        funext j; ext
        have hval := congrArg Fin.val (congrFun heq ⟨j.1, by omega⟩)
        dsimp only [polyIdx] at hval
        rw [dif_pos j.2, dif_pos j.2] at hval
        exact hval⟩
    change (∑ i : ((j : Fin (n - 1)) → Fin (a_3h j)),
        tprod K (fun d => (Pi.single (emb i d) (1 : K) : Fin (polyDims a_3h d) → K))) = _
    rw [← Finset.sum_map Finset.univ emb
      (fun idx => tprod K (fun d => (Pi.single (idx d) (1 : K) : Fin (polyDims a_3h d) → K)))]
    rw [← Finset.sum_subset (s₁ := Finset.univ.map emb) (Finset.subset_univ _)]
    · refine Finset.sum_congr rfl fun idx hidx => ?_
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hidx
      have hcoeff1 : coeff (emb i) = 1 := by
        change (if (polyIdx a_3h i v).1 = (polyIdx a_3h i u).1 + ∑ j : Fin (n - 2), (polyIdx a_3h i ⟨j.1, by omega⟩).1 then (1 : K) else 0) = 1
        have hv1 : ¬ v.1 < n - 1 := by dsimp [v]; omega
        have hu1 : u.1 < n - 1 := by dsimp [u]; omega
        have hv_val : (polyIdx a_3h i v).1 = ∑ j : Fin (n - 1), (i j).1 := by
          dsimp only [polyIdx]; rw [dif_neg hv1]
        have hu_val : (polyIdx a_3h i u).1 = (i ⟨u.1, hu1⟩).1 := by
          dsimp only [polyIdx]; rw [dif_pos hu1]
        have hj_val : ∀ j : Fin (n - 2), (polyIdx a_3h i ⟨j.1, by omega⟩).1 = (i ⟨j.1, by omega⟩).1 := fun j => by
          dsimp only [polyIdx]; rw [dif_pos (by omega : j.1 < n - 1)]
        rw [if_pos]
        rw [hv_val, hu_val]
        simp_rw [hj_val]
        have hn1 : (n - 2) + 1 = n - 1 := by omega
        let e : Fin ((n - 2) + 1) ≃ Fin (n - 1) := finCongr hn1
        rw [← e.sum_comp, Fin.sum_univ_castSucc, add_comm]
        rfl
      rw [hcoeff1, one_smul]
    · intro idx _ hnot
      by_cases heq : (idx v).1 = (idx u).1 + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1
      · exfalso; apply hnot
        let i_pre : (j : Fin (n - 1)) → Fin (a_3h j) := fun j =>
          Fin.cast (by dsimp only [polyDims]; rw [dif_pos j.2]) (idx ⟨j.1, by omega⟩)
        refine Finset.mem_map.mpr ⟨i_pre, Finset.mem_univ _, funext fun d => ?_⟩
        ext
        change (polyIdx a_3h i_pre d).1 = (idx d).1
        dsimp only [polyIdx]
        by_cases hd1 : d.1 < n - 1
        · rw [dif_pos hd1]; rfl
        · have hdv : d = v := Fin.ext (by have := d.2; dsimp [v]; omega)
          subst hdv; rw [dif_neg hd1, heq]
          have hn1 : (n - 2) + 1 = n - 1 := by omega
          let e : Fin ((n - 2) + 1) ≃ Fin (n - 1) := finCongr hn1
          rw [← e.sum_comp, Fin.sum_univ_castSucc, add_comm]
          congr 1
      · dsimp only [coeff]; rw [if_neg heq, zero_smul]
  change Degenerates { V := fun d => Fin (polyDims a_3h d) → K, t := _ }
      { V := fun d => Fin (polyDims a_3h d) → K, t := ∑ idx, coeff idx • PiTensorProduct.tprod K _ } at hdeg
  rw [← hsrc_eq] at hdeg
  exact hdeg

private lemma tripling_term0 {K : Type u} [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) {h : ℕ} (hh : 0 < h)
    (g0 : ∀ d : Fin n, (polyMulTensor K n (triplingExtendLast a_sh h)).V d →ₗ[K]
      (triplingATgt K hn3 a_sh h).V d)
    (hg0_sh : ∀ (d : Fin n) (hd : d.1 < n - 2) (g : Fin (polyDims (triplingExtendLast a_sh h) d) → K) col,
      g0 d g col = g (Fin.cast (by
        have hd1 : d.1 < n - 1 := by omega
        dsimp [polyDims, triplingExtendLast]; rw [dif_pos hd1, dif_pos hd, dif_pos hd1, dif_pos hd] :
          polyDims (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))) d =
          polyDims (triplingExtendLast a_sh h) d) col))
    (hg0_u : ∀ (g : Fin (polyDims (triplingExtendLast a_sh h) ⟨n - 2, by omega⟩) → K)
        (col : Fin (polyDims (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))) ⟨n - 2, by omega⟩)),
      g0 ⟨n - 2, by omega⟩ g col =
        if hc : col.1 < h then
          g (Fin.cast (by
            have hu1 : (n - 2 : ℕ) < n - 1 := by omega
            have hu2 : ¬ (n - 2 : ℕ) < n - 2 := lt_irrefl _
            dsimp [polyDims, triplingExtendLast]; rw [dif_pos hu1, dif_neg hu2] :
              h = polyDims (triplingExtendLast a_sh h) ⟨n - 2, _⟩) ⟨col.1, hc⟩)
        else 0)
    (hg0_v : ∀ (g : Fin (polyDims (triplingExtendLast a_sh h) ⟨n - 1, by omega⟩) → K)
        (col : Fin (polyDims (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))) ⟨n - 1, by omega⟩)),
      g0 ⟨n - 1, by omega⟩ g col =
        if hc : col.1 < h + ∑ j : Fin (n - 2), (a_sh j - 1) then
          g (Fin.cast (by
            have hv1 : ¬ (n - 1 : ℕ) < n - 1 := by omega
            dsimp [polyDims]; rw [dif_neg hv1, tripling_out_dim hn3 a_sh hh, add_comm] :
              h + ∑ j : Fin (n - 2), (a_sh j - 1) =
                polyDims (triplingExtendLast a_sh h) ⟨n - 1, _⟩) ⟨col.1, hc⟩)
        else 0) :
    let u : Fin n := ⟨n - 2, by omega⟩
    let v : Fin n := ⟨n - 1, by omega⟩
    let S_deg : ℕ := ∑ j : Fin (n - 2), (a_sh j - 1)
    let a_3h := triplingExtendLast a_sh (3 * h + S_deg)
    PiTensorProduct.map g0 (polyMulTensor K n (triplingExtendLast a_sh h)).t =
      ∑ idx : (∀ d : Fin n, Fin (polyDims a_3h d)),
        if (idx u).1 < h ∧ (idx v).1 < h + S_deg then
          (if (idx v).1 = (idx u).1 + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1 then (1 : K) else 0) •
            tprod K (fun d => (Pi.single (idx d) (1 : K) : Fin (polyDims a_3h d) → K))
        else 0 := by
  intro u v S_deg a_3h
  have huv : u ≠ v := fun heq => by simp only [u, v, Fin.mk.injEq] at heq; omega
  have hdim_3h_u : polyDims a_3h u = 3 * h + S_deg := by
    have hu1 : u.1 < n - 1 := by dsimp [u]; omega
    have hu2 : ¬ u.1 < n - 2 := by dsimp [u]; omega
    dsimp [polyDims, a_3h, triplingExtendLast]; rw [dif_pos hu1, dif_neg hu2]
  have hdim_3h_v : polyDims a_3h v = 3 * h + 2 * S_deg := by
    have hv1 : ¬ v.1 < n - 1 := by dsimp [v]; omega
    dsimp [polyDims]; rw [dif_neg hv1, tripling_out_dim hn3 a_sh (by omega)]
    dsimp [S_deg]; omega
  have hdim_Ch_u : polyDims (triplingExtendLast a_sh h) u = h := by
    have hu1 : u.1 < n - 1 := by dsimp [u]; omega
    have hu2 : ¬ u.1 < n - 2 := by dsimp [u]; omega
    dsimp [polyDims, triplingExtendLast]; rw [dif_pos hu1, dif_neg hu2]
  have hdim_Ch_v : polyDims (triplingExtendLast a_sh h) v = h + S_deg := by
    have hv1 : ¬ v.1 < n - 1 := by dsimp [v]; omega
    dsimp [polyDims]; rw [dif_neg hv1, tripling_out_dim hn3 a_sh hh, add_comm]
  change PiTensorProduct.map g0 (∑ i : ((j : Fin (n - 1)) → Fin (triplingExtendLast a_sh h j)),
      tprod K (fun d => (Pi.single (polyIdx (triplingExtendLast a_sh h) i d) (1 : K) :
        (polyMulTensor K n (triplingExtendLast a_sh h)).V d))) = _
  rw [map_sum]
  let emb0_fn : ((j : Fin (n - 1)) → Fin (triplingExtendLast a_sh h j)) →
      (∀ d : Fin n, Fin (polyDims a_3h d)) := fun i d =>
    if hd : d.1 < n - 2 then
      Fin.cast (by
        have hd1 : d.1 < n - 1 := by omega
        dsimp [polyDims, a_3h, triplingExtendLast]; rw [dif_pos hd1, dif_pos hd, dif_pos hd] :
          triplingExtendLast a_sh h ⟨d.1, _⟩ = polyDims a_3h d) (i ⟨d.1, by omega⟩)
    else if hdu : d = u then
      Fin.cast (hdu ▸ hdim_3h_u.symm) ⟨(Fin.cast hdim_Ch_u (polyIdx (triplingExtendLast a_sh h) i u)).1, by
        have := (Fin.cast hdim_Ch_u (polyIdx (triplingExtendLast a_sh h) i u)).2; omega⟩
    else
      Fin.cast (by
        have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h' => hdu (Fin.ext h'); dsimp [v]; omega)
        exact hdv ▸ hdim_3h_v.symm) ⟨(Fin.cast hdim_Ch_v (polyIdx (triplingExtendLast a_sh h) i v)).1, by
        have := (Fin.cast hdim_Ch_v (polyIdx (triplingExtendLast a_sh h) i v)).2; omega⟩
  let emb0 : ((j : Fin (n - 1)) → Fin (triplingExtendLast a_sh h j)) ↪
      (∀ d : Fin n, Fin (polyDims a_3h d)) :=
    ⟨emb0_fn, fun i₁ i₂ heq => by
      funext j; ext
      by_cases hj : j.1 < n - 2
      · have hv := congrArg Fin.val (congrFun heq ⟨j.1, by omega⟩)
        have h1 : (emb0_fn i₁ ⟨j.1, by omega⟩).1 = (i₁ j).1 := by
          dsimp only [emb0_fn]; rw [dif_pos hj]; rfl
        have h2 : (emb0_fn i₂ ⟨j.1, by omega⟩).1 = (i₂ j).1 := by
          dsimp only [emb0_fn]; rw [dif_pos hj]; rfl
        rw [h1, h2] at hv; exact hv
      · have hjv : j.1 = n - 2 := by have := j.2; omega
        have hj_eq : (⟨n - 2, by omega⟩ : Fin (n - 1)) = j := Fin.ext hjv.symm
        have hv := congrArg Fin.val (congrFun heq u)
        have hu2 : ¬ u.1 < n - 2 := by dsimp [u]; omega
        have hu1 : u.1 < n - 1 := by dsimp [u]; omega
        have h1 : (emb0_fn i₁ u).1 = (i₁ ⟨n - 2, by omega⟩).1 := by
          dsimp only [emb0_fn]; rw [dif_neg hu2, dif_pos rfl]
          simp only [Fin.val_cast, polyIdx, dif_pos hu1]; rfl
        have h2 : (emb0_fn i₂ u).1 = (i₂ ⟨n - 2, by omega⟩).1 := by
          dsimp only [emb0_fn]; rw [dif_neg hu2, dif_pos rfl]
          simp only [Fin.val_cast, polyIdx, dif_pos hu1]; rfl
        rw [h1, h2, hj_eq] at hv; exact hv⟩
  have hterm0_each : ∀ i,
      PiTensorProduct.map g0
        (tprod K (fun d => (Pi.single (polyIdx (triplingExtendLast a_sh h) i d) (1 : K) :
          (polyMulTensor K n (triplingExtendLast a_sh h)).V d))) =
      tprod K (fun d => (Pi.single (emb0 i d) (1 : K) : Fin (polyDims a_3h d) → K)) := fun i => by
    erw [PiTensorProduct.map_tprod]
    congr 1; funext d; funext col
    by_cases hd2 : d.1 < n - 2
    · rw [hg0_sh d hd2]
      have hdim_sh : polyDims a_3h d = polyDims (triplingExtendLast a_sh h) d := by
        have hd1 : d.1 < n - 1 := by omega
        dsimp only [polyDims, a_3h, triplingExtendLast]; rw [dif_pos hd1, dif_pos hd2, dif_pos hd1, dif_pos hd2]
      change (Pi.single (polyIdx (triplingExtendLast a_sh h) i d) (1 : K) :
          Fin (polyDims (triplingExtendLast a_sh h) d) → K) (Fin.cast hdim_sh col) =
        (Pi.single (emb0_fn i d) (1 : K) : Fin (polyDims a_3h d) → K) col
      have hemb_d : emb0_fn i d = Fin.cast hdim_sh.symm (polyIdx (triplingExtendLast a_sh h) i d) := by
        ext; dsimp only [emb0_fn]; rw [dif_pos hd2]
        simp only [Fin.val_cast, polyIdx, dif_pos (by omega : d.1 < n - 1)]
      rw [hemb_d, Pi.single_apply, Pi.single_apply]
      have hiff : Fin.cast hdim_sh col = polyIdx (triplingExtendLast a_sh h) i d ↔
          col = Fin.cast hdim_sh.symm (polyIdx (triplingExtendLast a_sh h) i d) := by
        constructor <;> intro h_eq <;> ext <;>
          have hv := congrArg Fin.val h_eq <;>
          simpa only [Fin.val_cast] using hv
      exact if_congr hiff rfl rfl
    · by_cases hdu : d = u
      · subst hdu; rw [hg0_u]
        change (if hc : col.1 < h then _ else 0) = (Pi.single (emb0_fn i u) (1 : K) : Fin (polyDims a_3h u) → K) col
        have hemb_u : emb0_fn i u = Fin.cast hdim_3h_u.symm
            ⟨(Fin.cast hdim_Ch_u (polyIdx (triplingExtendLast a_sh h) i u)).1, by
              have := (Fin.cast hdim_Ch_u (polyIdx (triplingExtendLast a_sh h) i u)).2; omega⟩ := by
          dsimp only [emb0_fn]; rw [dif_neg hd2, dif_pos rfl]
        rw [hemb_u]
        by_cases hc : col.1 < h
        · rw [dif_pos hc, Pi.single_apply, Pi.single_apply]
          have hiff : Fin.cast hdim_Ch_u.symm ⟨col.1, hc⟩ = polyIdx (triplingExtendLast a_sh h) i u ↔
              col = Fin.cast hdim_3h_u.symm ⟨(Fin.cast hdim_Ch_u (polyIdx (triplingExtendLast a_sh h) i u)).1, by
                have := (Fin.cast hdim_Ch_u (polyIdx (triplingExtendLast a_sh h) i u)).2; omega⟩ := by
            constructor <;> intro h_eq <;> ext <;> have hv := congrArg Fin.val h_eq <;>
              simpa only [Fin.val_cast] using hv
          exact if_congr hiff rfl rfl
        · rw [dif_neg hc, Pi.single_eq_of_ne]
          intro h_eq
          have hv := congrArg Fin.val h_eq
          simp only [Fin.val_cast] at hv
          have := (Fin.cast hdim_Ch_u (polyIdx (triplingExtendLast a_sh h) i u)).2
          omega
      · have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun heq => hdu (Fin.ext heq); dsimp [v]; omega)
        subst hdv; rw [hg0_v]
        change (if hc : col.1 < h + S_deg then _ else 0) =
          (Pi.single (emb0_fn i v) (1 : K) : Fin (polyDims a_3h v) → K) col
        have hemb_v : emb0_fn i v = Fin.cast hdim_3h_v.symm
            ⟨(Fin.cast hdim_Ch_v (polyIdx (triplingExtendLast a_sh h) i v)).1, by
              have := (Fin.cast hdim_Ch_v (polyIdx (triplingExtendLast a_sh h) i v)).2; omega⟩ := by
          dsimp only [emb0_fn]; rw [dif_neg hd2, dif_neg huv.symm]
        rw [hemb_v]
        by_cases hc : col.1 < h + S_deg
        · rw [dif_pos hc, Pi.single_apply, Pi.single_apply]
          have hiff : Fin.cast hdim_Ch_v.symm ⟨col.1, hc⟩ = polyIdx (triplingExtendLast a_sh h) i v ↔
              col = Fin.cast hdim_3h_v.symm ⟨(Fin.cast hdim_Ch_v (polyIdx (triplingExtendLast a_sh h) i v)).1, by
                have := (Fin.cast hdim_Ch_v (polyIdx (triplingExtendLast a_sh h) i v)).2; omega⟩ := by
            constructor <;> intro h_eq <;> ext <;> have hv := congrArg Fin.val h_eq <;>
              simpa only [Fin.val_cast] using hv
          exact if_congr hiff rfl rfl
        · rw [dif_neg hc, Pi.single_eq_of_ne]
          intro h_eq
          have hv := congrArg Fin.val h_eq
          simp only [Fin.val_cast] at hv
          have := (Fin.cast hdim_Ch_v (polyIdx (triplingExtendLast a_sh h) i v)).2
          omega
  simp_rw [hterm0_each]
  rw [← Finset.sum_map Finset.univ emb0
    (fun idx => tprod K (fun d => (Pi.single (idx d) (1 : K) : Fin (polyDims a_3h d) → K)))]
  rw [← Finset.sum_subset (s₁ := Finset.univ.map emb0) (Finset.subset_univ _)]
  · refine Finset.sum_congr rfl fun idx hidx => ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hidx
    have hu_lt : (emb0 i u).1 < h := by
      change (emb0_fn i u).1 < h
      dsimp only [emb0_fn]; rw [dif_neg (by dsimp [u]; omega), dif_pos rfl]
      simp only [Fin.val_cast]; exact (Fin.cast hdim_Ch_u (polyIdx (triplingExtendLast a_sh h) i u)).2
    have hv_lt : (emb0 i v).1 < h + S_deg := by
      change (emb0_fn i v).1 < h + S_deg
      dsimp only [emb0_fn]; rw [dif_neg (by dsimp [v]; omega), dif_neg huv.symm]
      simp only [Fin.val_cast]; exact (Fin.cast hdim_Ch_v (polyIdx (triplingExtendLast a_sh h) i v)).2
    have heq_v : (emb0 i v).1 = (emb0 i u).1 + ∑ j : Fin (n - 2), (emb0 i ⟨j.1, by omega⟩).1 := by
      change (emb0_fn i v).1 = (emb0_fn i u).1 + ∑ j : Fin (n - 2), (emb0_fn i ⟨j.1, by omega⟩).1
      have hemb_sh : ∀ j : Fin (n - 2), (emb0_fn i ⟨j.1, by omega⟩).1 = (i ⟨j.1, by omega⟩).1 := fun j => by
        dsimp only [emb0_fn]; rw [dif_pos j.2]; rfl
      have hemb_u : (emb0_fn i u).1 = (polyIdx (triplingExtendLast a_sh h) i u).1 := by
        dsimp only [emb0_fn]; rw [dif_neg (by dsimp [u]; omega), dif_pos rfl]; rfl
      have hemb_v : (emb0_fn i v).1 = (polyIdx (triplingExtendLast a_sh h) i v).1 := by
        dsimp only [emb0_fn]; rw [dif_neg (by dsimp [v]; omega), dif_neg huv.symm]; rfl
      rw [hemb_u, hemb_v]
      simp_rw [hemb_sh]
      have hv_val : (polyIdx (triplingExtendLast a_sh h) i v).1 = ∑ j : Fin (n - 1), (i j).1 := by
        dsimp only [polyIdx]; rw [dif_neg (by dsimp [v]; omega)]
      have hu_val : (polyIdx (triplingExtendLast a_sh h) i u).1 = (i ⟨u.1, by dsimp [u]; omega⟩).1 := by
        dsimp only [polyIdx]; rw [dif_pos (by dsimp [u]; omega)]
      rw [hv_val, hu_val]
      have hn1 : (n - 2) + 1 = n - 1 := by omega
      let e : Fin ((n - 2) + 1) ≃ Fin (n - 1) := finCongr hn1
      rw [← e.sum_comp, Fin.sum_univ_castSucc, add_comm]
      rfl
    have hcond_emb : (emb0 i u).1 < h ∧ (emb0 i v).1 < h + S_deg := ⟨hu_lt, hv_lt⟩
    rw [if_pos hcond_emb, if_pos heq_v, one_smul]
  · intro idx _ hnot
    by_cases hcond : (idx u).1 < h ∧ (idx v).1 < h + S_deg
    · by_cases heq : (idx v).1 = (idx u).1 + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1
      · exfalso; apply hnot
        let i_pre : (j : Fin (n - 1)) → Fin (triplingExtendLast a_sh h j) := fun j =>
          if hj : j.1 < n - 2 then
            Fin.cast (by
              have hj1 : j.1 < n - 1 := j.2
              dsimp [polyDims, a_3h, triplingExtendLast]; rw [if_pos hj1, dif_pos hj]
              rw [dif_pos hj] :
                polyDims a_3h ⟨j.1, _⟩ = triplingExtendLast a_sh h j) (idx ⟨j.1, by omega⟩)
          else
            Fin.cast (by dsimp [triplingExtendLast]; rw [dif_neg hj] : h = triplingExtendLast a_sh h j)
              ⟨(idx u).1, hcond.1⟩
        refine Finset.mem_map.mpr ⟨i_pre, Finset.mem_univ _, funext fun d => ?_⟩
        ext
        change (emb0_fn i_pre d).1 = (idx d).1
        dsimp only [emb0_fn]
        by_cases hd2 : d.1 < n - 2
        · rw [dif_pos hd2]; simp only [Fin.val_cast, i_pre, dif_pos hd2]
        · rw [dif_neg hd2]
          by_cases hdu : d = u
          · subst hdu; rw [dif_pos rfl]
            simp only [Fin.val_cast]
            dsimp only [polyIdx]; rw [dif_pos (by dsimp [u]; omega)]
            dsimp only [i_pre]; rw [dif_neg (by dsimp [u]; omega)]
            rfl
          · have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h' => hdu (Fin.ext h'); dsimp [v]; omega)
            subst hdv; rw [dif_neg huv.symm]
            simp only [Fin.val_cast]
            dsimp only [polyIdx]; rw [dif_neg (by dsimp [v]; omega), heq]
            have hn1 : (n - 2) + 1 = n - 1 := by omega
            let e : Fin ((n - 2) + 1) ≃ Fin (n - 1) := finCongr hn1
            rw [← e.sum_comp, Fin.sum_univ_castSucc, add_comm]
            have hlast : (i_pre (e (Fin.last (n - 2)))).1 = (idx u).1 := by
              dsimp only [i_pre]; rw [dif_neg (by simp [e])]; rfl
            have hsh : ∀ j : Fin (n - 2), (i_pre (e j.castSucc)).1 = (idx ⟨j.1, by omega⟩).1 := fun j => by
              dsimp only [i_pre]; rw [dif_pos (by simp [e, j.2])]; rfl
            rw [hlast]
            congr 1
            exact Finset.sum_congr rfl fun j _ => hsh j
      · rw [if_neg heq, zero_smul, ite_self]
    · rw [if_neg hcond]

private lemma tripling_term1 {K : Type u} [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) {h : ℕ} (hh : 0 < h)
    (g1 : ∀ d : Fin n, (middlePolyBlockObj K hn3 a_sh h).V d →ₗ[K] (triplingATgt K hn3 a_sh h).V d)
    (hg1_sh : ∀ (d : Fin n) (hd : d.1 < n - 2) (g : Fin (middlePolyDims hn3 a_sh h d) → K) col,
      g1 d g col = g (Fin.cast (by
        have hd1 : d.1 < n - 1 := by omega
        dsimp [polyDims, triplingExtendLast, middlePolyDims]; rw [dif_pos hd1, dif_pos hd, dif_pos hd] :
          polyDims (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))) d =
          middlePolyDims hn3 a_sh h d) col))
    (hg1_u : ∀ (g : Fin (middlePolyDims hn3 a_sh h ⟨n - 2, by omega⟩) → K)
        (col : Fin (polyDims (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))) ⟨n - 2, by omega⟩)),
      g1 ⟨n - 2, by omega⟩ g col =
        if hc : h ≤ col.1 ∧ col.1 < 2 * h + ∑ j : Fin (n - 2), (a_sh j - 1) then
          g (Fin.cast (by
            have hu2 : ¬ (n - 2 : ℕ) < n - 2 := lt_irrefl _
            dsimp [middlePolyDims]; rw [dif_neg hu2, if_pos rfl] :
              h + ∑ j : Fin (n - 2), (a_sh j - 1) =
                middlePolyDims hn3 a_sh h ⟨n - 2, _⟩) ⟨col.1 - h, by omega⟩)
        else 0)
    (hg1_v : ∀ (g : Fin (middlePolyDims hn3 a_sh h ⟨n - 1, by omega⟩) → K)
        (col : Fin (polyDims (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))) ⟨n - 1, by omega⟩)),
      g1 ⟨n - 1, by omega⟩ g col =
        if hc : h + ∑ j : Fin (n - 2), (a_sh j - 1) ≤ col.1 ∧ col.1 < 2 * h + ∑ j : Fin (n - 2), (a_sh j - 1) then
          g (Fin.cast (by
            have hv2 : ¬ (n - 1 : ℕ) < n - 2 := by omega
            have hv3 : (n - 1 : ℕ) ≠ n - 2 := by omega
            dsimp [middlePolyDims]; rw [dif_neg hv2, if_neg hv3] :
              h = middlePolyDims hn3 a_sh h ⟨n - 1, _⟩)
            ⟨col.1 - (h + ∑ j : Fin (n - 2), (a_sh j - 1)), by omega⟩)
        else 0) :
    let u : Fin n := ⟨n - 2, by omega⟩
    let v : Fin n := ⟨n - 1, by omega⟩
    let S_deg : ℕ := ∑ j : Fin (n - 2), (a_sh j - 1)
    let a_3h := triplingExtendLast a_sh (3 * h + S_deg)
    PiTensorProduct.map g1 (middlePolyBlockObj K hn3 a_sh h).t =
      ∑ idx : (∀ d : Fin n, Fin (polyDims a_3h d)),
        if (h ≤ (idx u).1 ∧ (idx u).1 < 2 * h + S_deg) ∧
           (h + S_deg ≤ (idx v).1 ∧ (idx v).1 < 2 * h + S_deg) then
          (if (idx v).1 = (idx u).1 + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1 then (1 : K) else 0) •
            tprod K (fun d => (Pi.single (idx d) (1 : K) : Fin (polyDims a_3h d) → K))
        else 0 := by
  intro u v S_deg a_3h
  have huv : u ≠ v := fun heq => by simp only [u, v, Fin.mk.injEq] at heq; omega
  have hdim_3h_u : polyDims a_3h u = 3 * h + S_deg := by
    have hu1 : u.1 < n - 1 := by dsimp [u]; omega
    have hu2 : ¬ u.1 < n - 2 := by dsimp [u]; omega
    dsimp [polyDims, a_3h, triplingExtendLast]; rw [dif_pos hu1, dif_neg hu2]
  have hdim_3h_v : polyDims a_3h v = 3 * h + 2 * S_deg := by
    have hv1 : ¬ v.1 < n - 1 := by dsimp [v]; omega
    dsimp [polyDims]; rw [dif_neg hv1, tripling_out_dim hn3 a_sh (by omega)]
    dsimp [S_deg]; omega
  have hdim_Bh_u : middlePolyDims hn3 a_sh h u = h + S_deg := by
    have hu2 : ¬ u.1 < n - 2 := by dsimp [u]; omega
    dsimp [middlePolyDims]; rw [dif_neg hu2, if_pos (by dsimp [u])]
  have hdim_Bh_v : middlePolyDims hn3 a_sh h v = h := by
    have hv2 : ¬ v.1 < n - 2 := by dsimp [v]; omega
    have hv3 : v.1 ≠ n - 2 := by dsimp [v]; omega
    dsimp [middlePolyDims]; rw [dif_neg hv2, if_neg hv3]
  change PiTensorProduct.map g1 (∑ idx₁ : (∀ d : Fin n, Fin (middlePolyDims hn3 a_sh h d)),
      if middlePolyPred hn3 a_sh idx₁ then
        tprod K (fun d => (Pi.single (idx₁ d) (1 : K) : (middlePolyBlockObj K hn3 a_sh h).V d))
      else 0) = _
  rw [map_sum]
  let emb1_fn : (∀ d : Fin n, Fin (middlePolyDims hn3 a_sh h d)) →
      (∀ d : Fin n, Fin (polyDims a_3h d)) := fun idx₁ d =>
    if hd : d.1 < n - 2 then
      Fin.cast (by
        have hd1 : d.1 < n - 1 := by omega
        dsimp [polyDims, a_3h, triplingExtendLast, middlePolyDims]; rw [dif_pos hd, dif_pos hd1, dif_pos hd] :
          middlePolyDims hn3 a_sh h d = polyDims a_3h d) (idx₁ d)
    else if hdu : d = u then
      Fin.cast (hdu ▸ hdim_3h_u.symm) ⟨h + (Fin.cast hdim_Bh_u (idx₁ u)).1, by
        have := (Fin.cast hdim_Bh_u (idx₁ u)).2; omega⟩
    else
      Fin.cast (by
        have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h' => hdu (Fin.ext h'); dsimp [v]; omega)
        exact hdv ▸ hdim_3h_v.symm) ⟨(h + S_deg) + (Fin.cast hdim_Bh_v (idx₁ v)).1, by
        have := (Fin.cast hdim_Bh_v (idx₁ v)).2; omega⟩
  let emb1 : (∀ d : Fin n, Fin (middlePolyDims hn3 a_sh h d)) ↪
      (∀ d : Fin n, Fin (polyDims a_3h d)) :=
    ⟨emb1_fn, fun i₁ i₂ heq => by
      funext d; ext
      have hv := congrArg Fin.val (congrFun heq d)
      by_cases hd : d.1 < n - 2
      · have h1 : (emb1_fn i₁ d).1 = (i₁ d).1 := by dsimp only [emb1_fn]; rw [dif_pos hd]; rfl
        have h2 : (emb1_fn i₂ d).1 = (i₂ d).1 := by dsimp only [emb1_fn]; rw [dif_pos hd]; rfl
        rw [h1, h2] at hv; exact hv
      · by_cases hdu : d = u
        · subst hdu
          have h1 : (emb1_fn i₁ u).1 = h + (i₁ u).1 := by
            dsimp only [emb1_fn]; rw [dif_neg hd, dif_pos rfl]; rfl
          have h2 : (emb1_fn i₂ u).1 = h + (i₂ u).1 := by
            dsimp only [emb1_fn]; rw [dif_neg hd, dif_pos rfl]; rfl
          rw [h1, h2] at hv; omega
        · have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h' => hdu (Fin.ext h'); dsimp [v]; omega)
          subst hdv
          have h1 : (emb1_fn i₁ v).1 = (h + S_deg) + (i₁ v).1 := by
            dsimp only [emb1_fn]; rw [dif_neg hd, dif_neg huv.symm]; rfl
          have h2 : (emb1_fn i₂ v).1 = (h + S_deg) + (i₂ v).1 := by
            dsimp only [emb1_fn]; rw [dif_neg hd, dif_neg huv.symm]; rfl
          rw [h1, h2] at hv; omega⟩
  have hterm1_each : ∀ idx₁,
      PiTensorProduct.map g1
        (if middlePolyPred hn3 a_sh idx₁ then
          tprod K (fun d => (Pi.single (idx₁ d) (1 : K) : (middlePolyBlockObj K hn3 a_sh h).V d))
        else 0) =
      if middlePolyPred hn3 a_sh idx₁ then
        tprod K (fun d => (Pi.single (emb1 idx₁ d) (1 : K) : Fin (polyDims a_3h d) → K))
      else 0 := fun idx₁ => by
    by_cases hp : middlePolyPred hn3 a_sh idx₁
    · rw [if_pos hp, if_pos hp]
      erw [PiTensorProduct.map_tprod]
      congr 1; funext d; funext col
      by_cases hd2 : d.1 < n - 2
      · rw [hg1_sh d hd2]
        have hdim_sh : polyDims a_3h d = middlePolyDims hn3 a_sh h d := by
          have hd1 : d.1 < n - 1 := by omega
          dsimp only [polyDims, a_3h, triplingExtendLast, middlePolyDims]; rw [dif_pos hd1, dif_pos hd2, dif_pos hd2]
        change (Pi.single (idx₁ d) (1 : K) : Fin (middlePolyDims hn3 a_sh h d) → K) (Fin.cast hdim_sh col) =
          (Pi.single (emb1_fn idx₁ d) (1 : K) : Fin (polyDims a_3h d) → K) col
        have hemb_d : emb1_fn idx₁ d = Fin.cast hdim_sh.symm (idx₁ d) := by
          ext; dsimp only [emb1_fn]; rw [dif_pos hd2]
        rw [hemb_d, Pi.single_apply, Pi.single_apply]
        have hiff : Fin.cast hdim_sh col = idx₁ d ↔ col = Fin.cast hdim_sh.symm (idx₁ d) := by
          constructor <;> intro h_eq <;> ext <;> have hv := congrArg Fin.val h_eq <;>
            simpa only [Fin.val_cast] using hv
        exact if_congr hiff rfl rfl
      · by_cases hdu : d = u
        · subst hdu; rw [hg1_u]
          change (if hc : h ≤ col.1 ∧ col.1 < 2 * h + S_deg then _ else 0) =
            (Pi.single (emb1_fn idx₁ u) (1 : K) : Fin (polyDims a_3h u) → K) col
          have hemb_u : emb1_fn idx₁ u = Fin.cast hdim_3h_u.symm
              ⟨h + (Fin.cast hdim_Bh_u (idx₁ u)).1, by
                have := (Fin.cast hdim_Bh_u (idx₁ u)).2; omega⟩ := by
            dsimp only [emb1_fn]; rw [dif_neg hd2, dif_pos rfl]
          rw [hemb_u]
          by_cases hc : h ≤ col.1 ∧ col.1 < 2 * h + S_deg
          · rw [dif_pos hc, Pi.single_apply, Pi.single_apply]
            have hlt_u : (Fin.cast hdim_Bh_u (idx₁ u)).1 < h + S_deg := (Fin.cast hdim_Bh_u (idx₁ u)).2
            have hlt_col : col.1 < 3 * h + S_deg := Nat.lt_of_lt_of_eq col.2 hdim_3h_u
            have hiff : Fin.cast hdim_Bh_u.symm ⟨col.1 - h, by omega⟩ = idx₁ u ↔
                col = Fin.cast hdim_3h_u.symm ⟨h + (Fin.cast hdim_Bh_u (idx₁ u)).1, by omega⟩ := by
              constructor <;> intro h_eq <;> ext <;> have hv := congrArg Fin.val h_eq <;>
                simp only [Fin.val_cast] at hlt_u hv ⊢ <;> omega
            exact if_congr hiff rfl rfl
          · rw [dif_neg hc, Pi.single_eq_of_ne]
            intro h_eq
            have hv := congrArg Fin.val h_eq
            simp only [Fin.val_cast] at hv
            have := (Fin.cast hdim_Bh_u (idx₁ u)).2
            omega
        · have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h' => hdu (Fin.ext h'); dsimp [v]; omega)
          subst hdv; rw [hg1_v]
          change (if hc : h + S_deg ≤ col.1 ∧ col.1 < 2 * h + S_deg then _ else 0) =
            (Pi.single (emb1_fn idx₁ v) (1 : K) : Fin (polyDims a_3h v) → K) col
          have hemb_v : emb1_fn idx₁ v = Fin.cast hdim_3h_v.symm
              ⟨(h + S_deg) + (Fin.cast hdim_Bh_v (idx₁ v)).1, by
                have := (Fin.cast hdim_Bh_v (idx₁ v)).2; omega⟩ := by
            dsimp only [emb1_fn]; rw [dif_neg hd2, dif_neg huv.symm]
          rw [hemb_v]
          by_cases hc : h + S_deg ≤ col.1 ∧ col.1 < 2 * h + S_deg
          · rw [dif_pos hc, Pi.single_apply, Pi.single_apply]
            have hlt_v : (Fin.cast hdim_Bh_v (idx₁ v)).1 < h := (Fin.cast hdim_Bh_v (idx₁ v)).2
            have hlt_col : col.1 < 3 * h + 2 * S_deg := Nat.lt_of_lt_of_eq col.2 hdim_3h_v
            have hiff : Fin.cast hdim_Bh_v.symm ⟨col.1 - (h + S_deg), by omega⟩ = idx₁ v ↔
                col = Fin.cast hdim_3h_v.symm ⟨(h + S_deg) + (Fin.cast hdim_Bh_v (idx₁ v)).1, by omega⟩ := by
              constructor <;> intro h_eq <;> ext <;> have hv := congrArg Fin.val h_eq <;>
                simp only [Fin.val_cast] at hlt_v hv ⊢ <;> omega
            exact if_congr hiff rfl rfl
          · rw [dif_neg hc, Pi.single_eq_of_ne]
            intro h_eq
            have hv := congrArg Fin.val h_eq
            simp only [Fin.val_cast] at hv
            have := (Fin.cast hdim_Bh_v (idx₁ v)).2
            omega
    · rw [if_neg hp, if_neg hp, map_zero]
  simp_rw [hterm1_each]
  symm
  rw [← Finset.sum_subset (s₁ := Finset.univ.map emb1) (Finset.subset_univ _)]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun idx₁ _ => ?_
    have hu_rng : h ≤ (emb1 idx₁ u).1 ∧ (emb1 idx₁ u).1 < 2 * h + S_deg := by
      change h ≤ (emb1_fn idx₁ u).1 ∧ (emb1_fn idx₁ u).1 < 2 * h + S_deg
      dsimp only [emb1_fn]; rw [dif_neg (by dsimp [u]; omega), dif_pos rfl]
      simp only [Fin.val_cast]; have := (Fin.cast hdim_Bh_u (idx₁ u)).2; omega
    have hv_rng : h + S_deg ≤ (emb1 idx₁ v).1 ∧ (emb1 idx₁ v).1 < 2 * h + S_deg := by
      change h + S_deg ≤ (emb1_fn idx₁ v).1 ∧ (emb1_fn idx₁ v).1 < 2 * h + S_deg
      dsimp only [emb1_fn]; rw [dif_neg (by dsimp [v]; omega), dif_neg huv.symm]
      simp only [Fin.val_cast]; have := (Fin.cast hdim_Bh_v (idx₁ v)).2; omega
    have hpred_iff : middlePolyPred hn3 a_sh idx₁ ↔
        (emb1 idx₁ v).1 = (emb1 idx₁ u).1 + ∑ j : Fin (n - 2), (emb1 idx₁ ⟨j.1, by omega⟩).1 := by
      change (idx₁ u).1 + ∑ j : Fin (n - 2), (idx₁ ⟨j.1, by omega⟩).1 = S_deg + (idx₁ v).1 ↔
        (emb1_fn idx₁ v).1 = (emb1_fn idx₁ u).1 + ∑ j : Fin (n - 2), (emb1_fn idx₁ ⟨j.1, by omega⟩).1
      have hemb_u : (emb1_fn idx₁ u).1 = h + (idx₁ u).1 := by
        dsimp only [emb1_fn]; rw [dif_neg (by dsimp [u]; omega), dif_pos rfl]; rfl
      have hemb_v : (emb1_fn idx₁ v).1 = (h + S_deg) + (idx₁ v).1 := by
        dsimp only [emb1_fn]; rw [dif_neg (by dsimp [v]; omega), dif_neg huv.symm]; rfl
      have hemb_sh : ∀ j : Fin (n - 2), (emb1_fn idx₁ ⟨j.1, by omega⟩).1 = (idx₁ ⟨j.1, by omega⟩).1 := fun j => by
        dsimp only [emb1_fn]; rw [dif_pos j.2]; rfl
      rw [hemb_u, hemb_v]
      simp_rw [hemb_sh]
      omega
    have hcond_emb : (h ≤ (emb1 idx₁ u).1 ∧ (emb1 idx₁ u).1 < 2 * h + S_deg) ∧
        (h + S_deg ≤ (emb1 idx₁ v).1 ∧ (emb1 idx₁ v).1 < 2 * h + S_deg) := ⟨hu_rng, hv_rng⟩
    rw [if_pos hcond_emb]
    by_cases hp : middlePolyPred hn3 a_sh idx₁
    · rw [if_pos hp, if_pos (hpred_iff.mp hp), one_smul]
    · rw [if_neg hp, if_neg (mt hpred_iff.mpr hp), zero_smul]
  · intro idx _ hnot
    by_cases hcond : (h ≤ (idx u).1 ∧ (idx u).1 < 2 * h + S_deg) ∧
        (h + S_deg ≤ (idx v).1 ∧ (idx v).1 < 2 * h + S_deg)
    · exfalso; apply hnot
      let idx₁_pre : ∀ d : Fin n, Fin (middlePolyDims hn3 a_sh h d) := fun d =>
        if hd : d.1 < n - 2 then
          Fin.cast (by
            have hd1 : d.1 < n - 1 := by omega
            dsimp [polyDims, a_3h, triplingExtendLast, middlePolyDims]; rw [dif_pos hd1, dif_pos hd, dif_pos hd] :
              polyDims a_3h d = middlePolyDims hn3 a_sh h d) (idx d)
        else if hdu : d = u then
          Fin.cast (hdu ▸ hdim_Bh_u.symm) ⟨(idx u).1 - h, by omega⟩
        else
          Fin.cast (by
            have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h' => hdu (Fin.ext h'); dsimp [v]; omega)
            exact hdv ▸ hdim_Bh_v.symm) ⟨(idx v).1 - (h + S_deg), by omega⟩
      refine Finset.mem_map.mpr ⟨idx₁_pre, Finset.mem_univ _, funext fun d => ?_⟩
      ext
      change (emb1_fn idx₁_pre d).1 = (idx d).1
      by_cases hd2 : d.1 < n - 2
      · dsimp only [emb1_fn]; rw [dif_pos hd2]; simp only [Fin.val_cast, idx₁_pre, dif_pos hd2]
      · by_cases hdu : d = u
        · subst hdu
          have hu_pre : (idx₁_pre u).1 = (idx u).1 - h := by
            dsimp only [idx₁_pre]; rw [dif_neg hd2, dif_pos rfl]; rfl
          have h1 : (emb1_fn idx₁_pre u).1 = h + (idx₁_pre u).1 := by
            dsimp only [emb1_fn]; rw [dif_neg hd2, dif_pos rfl]; rfl
          rw [h1, hu_pre]; omega
        · have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h' => hdu (Fin.ext h'); dsimp [v]; omega)
          subst hdv
          have hv_pre : (idx₁_pre v).1 = (idx v).1 - (h + S_deg) := by
            dsimp only [idx₁_pre]; rw [dif_neg hd2, dif_neg huv.symm]; rfl
          have h1 : (emb1_fn idx₁_pre v).1 = (h + S_deg) + (idx₁_pre v).1 := by
            dsimp only [emb1_fn]; rw [dif_neg hd2, dif_neg huv.symm]; rfl
          rw [h1, hv_pre]; omega
    · rw [if_neg hcond]

private lemma tripling_term2 {K : Type u} [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) {h : ℕ} (hh : 0 < h)
    (g2 : ∀ d : Fin n, (polyMulTensor K n (triplingExtendLast a_sh h)).V d →ₗ[K]
      (triplingATgt K hn3 a_sh h).V d)
    (hg2_sh : ∀ (d : Fin n) (hd : d.1 < n - 2) (g : Fin (polyDims (triplingExtendLast a_sh h) d) → K) col,
      g2 d g col = g (Fin.cast (by
        have hd1 : d.1 < n - 1 := by omega
        dsimp [polyDims, triplingExtendLast]; rw [dif_pos hd1, dif_pos hd, dif_pos hd1, dif_pos hd] :
          polyDims (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))) d =
          polyDims (triplingExtendLast a_sh h) d) col))
    (hg2_u : ∀ (g : Fin (polyDims (triplingExtendLast a_sh h) ⟨n - 2, by omega⟩) → K)
        (col : Fin (polyDims (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))) ⟨n - 2, by omega⟩)),
      g2 ⟨n - 2, by omega⟩ g col =
        if hc : 2 * h + ∑ j : Fin (n - 2), (a_sh j - 1) ≤ col.1 then
          g (Fin.cast (by
            have hu1 : (n - 2 : ℕ) < n - 1 := by omega
            have hu2 : ¬ (n - 2 : ℕ) < n - 2 := lt_irrefl _
            dsimp [polyDims, triplingExtendLast]; rw [dif_pos hu1, dif_neg hu2] :
              h = polyDims (triplingExtendLast a_sh h) ⟨n - 2, _⟩)
            ⟨col.1 - (2 * h + ∑ j : Fin (n - 2), (a_sh j - 1)), by
              have hu1 : (n - 2 : ℕ) < n - 1 := by omega
              have hu2 : ¬ (n - 2 : ℕ) < n - 2 := lt_irrefl _
              have hlt := Nat.lt_of_lt_of_eq col.2 (by
                dsimp [polyDims, triplingExtendLast]; rw [dif_pos hu1, dif_neg hu2] :
                  polyDims (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))) ⟨n - 2, _⟩ =
                  3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))
              omega⟩)
        else 0)
    (hg2_v : ∀ (g : Fin (polyDims (triplingExtendLast a_sh h) ⟨n - 1, by omega⟩) → K)
        (col : Fin (polyDims (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))) ⟨n - 1, by omega⟩)),
      g2 ⟨n - 1, by omega⟩ g col =
        if hc : 2 * h + ∑ j : Fin (n - 2), (a_sh j - 1) ≤ col.1 then
          g (Fin.cast (by
            have hv1 : ¬ (n - 1 : ℕ) < n - 1 := by omega
            dsimp [polyDims]; rw [dif_neg hv1, tripling_out_dim hn3 a_sh hh, add_comm] :
              h + ∑ j : Fin (n - 2), (a_sh j - 1) =
                polyDims (triplingExtendLast a_sh h) ⟨n - 1, _⟩)
            ⟨col.1 - (2 * h + ∑ j : Fin (n - 2), (a_sh j - 1)), by
              have hv1 : ¬ (n - 1 : ℕ) < n - 1 := by omega
              have hlt := Nat.lt_of_lt_of_eq col.2 (by
                dsimp [polyDims]; rw [dif_neg hv1, tripling_out_dim hn3 a_sh (by omega)] :
                  polyDims (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))) ⟨n - 1, _⟩ =
                  ∑ j : Fin (n - 2), (a_sh j - 1) + (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1)))
              omega⟩)
        else 0) :
    let u : Fin n := ⟨n - 2, by omega⟩
    let v : Fin n := ⟨n - 1, by omega⟩
    let S_deg : ℕ := ∑ j : Fin (n - 2), (a_sh j - 1)
    let a_3h := triplingExtendLast a_sh (3 * h + S_deg)
    PiTensorProduct.map g2 (polyMulTensor K n (triplingExtendLast a_sh h)).t =
      ∑ idx : (∀ d : Fin n, Fin (polyDims a_3h d)),
        if 2 * h + S_deg ≤ (idx u).1 ∧ 2 * h + S_deg ≤ (idx v).1 then
          (if (idx v).1 = (idx u).1 + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1 then (1 : K) else 0) •
            tprod K (fun d => (Pi.single (idx d) (1 : K) : Fin (polyDims a_3h d) → K))
        else 0 := by
  intro u v S_deg a_3h
  have huv : u ≠ v := fun heq => by simp only [u, v, Fin.mk.injEq] at heq; omega
  have hdim_3h_u : polyDims a_3h u = 3 * h + S_deg := by
    have hu1 : u.1 < n - 1 := by dsimp [u]; omega
    have hu2 : ¬ u.1 < n - 2 := by dsimp [u]; omega
    dsimp [polyDims, a_3h, triplingExtendLast]; rw [dif_pos hu1, dif_neg hu2]
  have hdim_3h_v : polyDims a_3h v = 3 * h + 2 * S_deg := by
    have hv1 : ¬ v.1 < n - 1 := by dsimp [v]; omega
    dsimp [polyDims]; rw [dif_neg hv1, tripling_out_dim hn3 a_sh (by omega)]
    dsimp [S_deg]; omega
  have hdim_Ch_u : polyDims (triplingExtendLast a_sh h) u = h := by
    have hu1 : u.1 < n - 1 := by dsimp [u]; omega
    have hu2 : ¬ u.1 < n - 2 := by dsimp [u]; omega
    dsimp [polyDims, triplingExtendLast]; rw [dif_pos hu1, dif_neg hu2]
  have hdim_Ch_v : polyDims (triplingExtendLast a_sh h) v = h + S_deg := by
    have hv1 : ¬ v.1 < n - 1 := by dsimp [v]; omega
    dsimp [polyDims]; rw [dif_neg hv1, tripling_out_dim hn3 a_sh hh, add_comm]
  change PiTensorProduct.map g2 (∑ i : ((j : Fin (n - 1)) → Fin (triplingExtendLast a_sh h j)),
      tprod K (fun d => (Pi.single (polyIdx (triplingExtendLast a_sh h) i d) (1 : K) :
        (polyMulTensor K n (triplingExtendLast a_sh h)).V d))) = _
  rw [map_sum]
  let emb2_fn : ((j : Fin (n - 1)) → Fin (triplingExtendLast a_sh h j)) →
      (∀ d : Fin n, Fin (polyDims a_3h d)) := fun i d =>
    if hd : d.1 < n - 2 then
      Fin.cast (by
        have hd1 : d.1 < n - 1 := by omega
        dsimp [polyDims, a_3h, triplingExtendLast]; rw [dif_pos hd1, dif_pos hd, dif_pos hd] :
          triplingExtendLast a_sh h ⟨d.1, _⟩ = polyDims a_3h d) (i ⟨d.1, by omega⟩)
    else if hdu : d = u then
      Fin.cast (hdu ▸ hdim_3h_u.symm) ⟨(2 * h + S_deg) + (Fin.cast hdim_Ch_u (polyIdx (triplingExtendLast a_sh h) i u)).1, by
        have := (Fin.cast hdim_Ch_u (polyIdx (triplingExtendLast a_sh h) i u)).2; omega⟩
    else
      Fin.cast (by
        have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h' => hdu (Fin.ext h'); dsimp [v]; omega)
        exact hdv ▸ hdim_3h_v.symm) ⟨(2 * h + S_deg) + (Fin.cast hdim_Ch_v (polyIdx (triplingExtendLast a_sh h) i v)).1, by
        have := (Fin.cast hdim_Ch_v (polyIdx (triplingExtendLast a_sh h) i v)).2; omega⟩
  let emb2 : ((j : Fin (n - 1)) → Fin (triplingExtendLast a_sh h j)) ↪
      (∀ d : Fin n, Fin (polyDims a_3h d)) :=
    ⟨emb2_fn, fun i₁ i₂ heq => by
      funext j; ext
      by_cases hj : j.1 < n - 2
      · have hv := congrArg Fin.val (congrFun heq ⟨j.1, by omega⟩)
        have h1 : (emb2_fn i₁ ⟨j.1, by omega⟩).1 = (i₁ j).1 := by
          dsimp only [emb2_fn]; rw [dif_pos hj]; rfl
        have h2 : (emb2_fn i₂ ⟨j.1, by omega⟩).1 = (i₂ j).1 := by
          dsimp only [emb2_fn]; rw [dif_pos hj]; rfl
        rw [h1, h2] at hv; exact hv
      · have hjv : j.1 = n - 2 := by have := j.2; omega
        have hj_eq : (⟨n - 2, by omega⟩ : Fin (n - 1)) = j := Fin.ext hjv.symm
        have hv := congrArg Fin.val (congrFun heq u)
        have hu2 : ¬ u.1 < n - 2 := by dsimp [u]; omega
        have hu1 : u.1 < n - 1 := by dsimp [u]; omega
        have h1 : (emb2_fn i₁ u).1 = (2 * h + S_deg) + (i₁ ⟨n - 2, by omega⟩).1 := by
          dsimp only [emb2_fn]; rw [dif_neg hu2, dif_pos rfl]
          simp only [Fin.val_cast, polyIdx, dif_pos hu1]; rfl
        have h2 : (emb2_fn i₂ u).1 = (2 * h + S_deg) + (i₂ ⟨n - 2, by omega⟩).1 := by
          dsimp only [emb2_fn]; rw [dif_neg hu2, dif_pos rfl]
          simp only [Fin.val_cast, polyIdx, dif_pos hu1]; rfl
        rw [h1, h2, hj_eq] at hv; omega⟩
  have hterm2_each : ∀ i,
      PiTensorProduct.map g2
        (tprod K (fun d => (Pi.single (polyIdx (triplingExtendLast a_sh h) i d) (1 : K) :
          (polyMulTensor K n (triplingExtendLast a_sh h)).V d))) =
      tprod K (fun d => (Pi.single (emb2 i d) (1 : K) : Fin (polyDims a_3h d) → K)) := fun i => by
    erw [PiTensorProduct.map_tprod]
    congr 1; funext d; funext col
    by_cases hd2 : d.1 < n - 2
    · rw [hg2_sh d hd2]
      have hdim_sh : polyDims a_3h d = polyDims (triplingExtendLast a_sh h) d := by
        have hd1 : d.1 < n - 1 := by omega
        dsimp only [polyDims, a_3h, triplingExtendLast]; rw [dif_pos hd1, dif_pos hd2, dif_pos hd1, dif_pos hd2]
      change (Pi.single (polyIdx (triplingExtendLast a_sh h) i d) (1 : K) :
          Fin (polyDims (triplingExtendLast a_sh h) d) → K) (Fin.cast hdim_sh col) =
        (Pi.single (emb2_fn i d) (1 : K) : Fin (polyDims a_3h d) → K) col
      have hemb_d : emb2_fn i d = Fin.cast hdim_sh.symm (polyIdx (triplingExtendLast a_sh h) i d) := by
        ext; dsimp only [emb2_fn]; rw [dif_pos hd2]
        simp only [Fin.val_cast, polyIdx, dif_pos (by omega : d.1 < n - 1)]
      rw [hemb_d, Pi.single_apply, Pi.single_apply]
      have hiff : Fin.cast hdim_sh col = polyIdx (triplingExtendLast a_sh h) i d ↔
          col = Fin.cast hdim_sh.symm (polyIdx (triplingExtendLast a_sh h) i d) := by
        constructor <;> intro h_eq <;> ext <;>
          have hv := congrArg Fin.val h_eq <;>
          simpa only [Fin.val_cast] using hv
      exact if_congr hiff rfl rfl
    · by_cases hdu : d = u
      · subst hdu; rw [hg2_u]
        change (if hc : 2 * h + S_deg ≤ col.1 then _ else 0) =
          (Pi.single (emb2_fn i u) (1 : K) : Fin (polyDims a_3h u) → K) col
        have hemb_u : emb2_fn i u = Fin.cast hdim_3h_u.symm
            ⟨(2 * h + S_deg) + (Fin.cast hdim_Ch_u (polyIdx (triplingExtendLast a_sh h) i u)).1, by
              have := (Fin.cast hdim_Ch_u (polyIdx (triplingExtendLast a_sh h) i u)).2; omega⟩ := by
          dsimp only [emb2_fn]; rw [dif_neg hd2, dif_pos rfl]
        rw [hemb_u]
        by_cases hc : 2 * h + S_deg ≤ col.1
        · rw [dif_pos hc, Pi.single_apply, Pi.single_apply]
          have hlt_u : (Fin.cast hdim_Ch_u (polyIdx (triplingExtendLast a_sh h) i u)).1 < h :=
            (Fin.cast hdim_Ch_u (polyIdx (triplingExtendLast a_sh h) i u)).2
          have hlt_col : col.1 < 3 * h + S_deg := Nat.lt_of_lt_of_eq col.2 hdim_3h_u
          have hiff : Fin.cast hdim_Ch_u.symm ⟨col.1 - (2 * h + S_deg), by omega⟩ = polyIdx (triplingExtendLast a_sh h) i u ↔
              col = Fin.cast hdim_3h_u.symm ⟨(2 * h + S_deg) + (Fin.cast hdim_Ch_u (polyIdx (triplingExtendLast a_sh h) i u)).1, by omega⟩ := by
            constructor <;> intro h_eq <;> ext <;> have hv := congrArg Fin.val h_eq <;>
              simp only [Fin.val_cast] at hlt_u hv ⊢ <;> omega
          exact if_congr hiff rfl rfl
        · rw [dif_neg hc, Pi.single_eq_of_ne]
          intro h_eq
          have hv := congrArg Fin.val h_eq
          simp only [Fin.val_cast] at hv
          omega
      · have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun heq => hdu (Fin.ext heq); dsimp [v]; omega)
        subst hdv; rw [hg2_v]
        change (if hc : 2 * h + S_deg ≤ col.1 then _ else 0) =
          (Pi.single (emb2_fn i v) (1 : K) : Fin (polyDims a_3h v) → K) col
        have hemb_v : emb2_fn i v = Fin.cast hdim_3h_v.symm
            ⟨(2 * h + S_deg) + (Fin.cast hdim_Ch_v (polyIdx (triplingExtendLast a_sh h) i v)).1, by
              have := (Fin.cast hdim_Ch_v (polyIdx (triplingExtendLast a_sh h) i v)).2; omega⟩ := by
          dsimp only [emb2_fn]; rw [dif_neg hd2, dif_neg huv.symm]
        rw [hemb_v]
        by_cases hc : 2 * h + S_deg ≤ col.1
        · rw [dif_pos hc, Pi.single_apply, Pi.single_apply]
          have hlt_v : (Fin.cast hdim_Ch_v (polyIdx (triplingExtendLast a_sh h) i v)).1 < h + S_deg :=
            (Fin.cast hdim_Ch_v (polyIdx (triplingExtendLast a_sh h) i v)).2
          have hlt_col : col.1 < 3 * h + 2 * S_deg := Nat.lt_of_lt_of_eq col.2 hdim_3h_v
          have hiff : Fin.cast hdim_Ch_v.symm ⟨col.1 - (2 * h + S_deg), by omega⟩ = polyIdx (triplingExtendLast a_sh h) i v ↔
              col = Fin.cast hdim_3h_v.symm ⟨(2 * h + S_deg) + (Fin.cast hdim_Ch_v (polyIdx (triplingExtendLast a_sh h) i v)).1, by omega⟩ := by
            constructor <;> intro h_eq <;> ext <;> have hv := congrArg Fin.val h_eq <;>
              simp only [Fin.val_cast] at hlt_v hv ⊢ <;> omega
          exact if_congr hiff rfl rfl
        · rw [dif_neg hc, Pi.single_eq_of_ne]
          intro h_eq
          have hv := congrArg Fin.val h_eq
          simp only [Fin.val_cast] at hv
          omega
  simp_rw [hterm2_each]
  rw [← Finset.sum_map Finset.univ emb2
    (fun idx => tprod K (fun d => (Pi.single (idx d) (1 : K) : Fin (polyDims a_3h d) → K)))]
  rw [← Finset.sum_subset (s₁ := Finset.univ.map emb2) (Finset.subset_univ _)]
  · refine Finset.sum_congr rfl fun idx hidx => ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hidx
    have hu_ge : 2 * h + S_deg ≤ (emb2 i u).1 := by
      change 2 * h + S_deg ≤ (emb2_fn i u).1
      dsimp only [emb2_fn]; rw [dif_neg (by dsimp [u]; omega), dif_pos rfl]
      simp only [Fin.val_cast]; omega
    have hv_ge : 2 * h + S_deg ≤ (emb2 i v).1 := by
      change 2 * h + S_deg ≤ (emb2_fn i v).1
      dsimp only [emb2_fn]; rw [dif_neg (by dsimp [v]; omega), dif_neg huv.symm]
      simp only [Fin.val_cast]; omega
    have heq_v : (emb2 i v).1 = (emb2 i u).1 + ∑ j : Fin (n - 2), (emb2 i ⟨j.1, by omega⟩).1 := by
      change (emb2_fn i v).1 = (emb2_fn i u).1 + ∑ j : Fin (n - 2), (emb2_fn i ⟨j.1, by omega⟩).1
      have hemb_sh : ∀ j : Fin (n - 2), (emb2_fn i ⟨j.1, by omega⟩).1 = (i ⟨j.1, by omega⟩).1 := fun j => by
        dsimp only [emb2_fn]; rw [dif_pos j.2]; rfl
      have hemb_u : (emb2_fn i u).1 = (2 * h + S_deg) + (polyIdx (triplingExtendLast a_sh h) i u).1 := by
        dsimp only [emb2_fn]; rw [dif_neg (by dsimp [u]; omega), dif_pos rfl]; rfl
      have hemb_v : (emb2_fn i v).1 = (2 * h + S_deg) + (polyIdx (triplingExtendLast a_sh h) i v).1 := by
        dsimp only [emb2_fn]; rw [dif_neg (by dsimp [v]; omega), dif_neg huv.symm]; rfl
      rw [hemb_u, hemb_v]
      simp_rw [hemb_sh]
      have hv_val : (polyIdx (triplingExtendLast a_sh h) i v).1 = ∑ j : Fin (n - 1), (i j).1 := by
        dsimp only [polyIdx]; rw [dif_neg (by dsimp [v]; omega)]
      have hu_val : (polyIdx (triplingExtendLast a_sh h) i u).1 = (i ⟨u.1, by dsimp [u]; omega⟩).1 := by
        dsimp only [polyIdx]; rw [dif_pos (by dsimp [u]; omega)]
      rw [hv_val, hu_val]
      have hn1 : (n - 2) + 1 = n - 1 := by omega
      let e : Fin ((n - 2) + 1) ≃ Fin (n - 1) := finCongr hn1
      have hsum_i : ∑ j : Fin (n - 1), (i j).1 =
          (i ⟨u.1, by dsimp [u]; omega⟩).1 + ∑ j : Fin (n - 2), (i ⟨j.1, by omega⟩).1 := by
        rw [← e.sum_comp, Fin.sum_univ_castSucc, add_comm]
        congr 1
      rw [hsum_i]
      omega
    have hcond_emb : 2 * h + S_deg ≤ (emb2 i u).1 ∧ 2 * h + S_deg ≤ (emb2 i v).1 := ⟨hu_ge, hv_ge⟩
    rw [if_pos hcond_emb, if_pos heq_v, one_smul]
  · intro idx _ hnot
    by_cases hcond : 2 * h + S_deg ≤ (idx u).1 ∧ 2 * h + S_deg ≤ (idx v).1
    · by_cases heq : (idx v).1 = (idx u).1 + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1
      · exfalso; apply hnot
        have hu_lt_3h : (idx u).1 < 3 * h + S_deg :=
          Nat.lt_of_lt_of_eq (idx u).2 hdim_3h_u
        let i_pre : (j : Fin (n - 1)) → Fin (triplingExtendLast a_sh h j) := fun j =>
          if hj : j.1 < n - 2 then
            Fin.cast (by
              have hj1 : j.1 < n - 1 := j.2
              dsimp [polyDims, a_3h, triplingExtendLast]; rw [if_pos hj1, dif_pos hj]
              rw [dif_pos hj] :
                polyDims a_3h ⟨j.1, _⟩ = triplingExtendLast a_sh h j) (idx ⟨j.1, by omega⟩)
          else
            Fin.cast (by dsimp [triplingExtendLast]; rw [dif_neg hj] : h = triplingExtendLast a_sh h j)
              ⟨(idx u).1 - (2 * h + S_deg), by omega⟩
        refine Finset.mem_map.mpr ⟨i_pre, Finset.mem_univ _, funext fun d => ?_⟩
        ext
        change (emb2_fn i_pre d).1 = (idx d).1
        dsimp only [emb2_fn]
        by_cases hd2 : d.1 < n - 2
        · rw [dif_pos hd2]; simp only [Fin.val_cast, i_pre, dif_pos hd2]
        · rw [dif_neg hd2]
          by_cases hdu : d = u
          · subst hdu; rw [dif_pos rfl]
            simp only [Fin.val_cast]
            dsimp only [polyIdx]; rw [dif_pos (by dsimp [u]; omega)]
            dsimp only [i_pre]; rw [dif_neg (by dsimp [u]; omega)]
            simp only [Fin.val_cast]; omega
          · have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h' => hdu (Fin.ext h'); dsimp [v]; omega)
            subst hdv; rw [dif_neg huv.symm]
            simp only [Fin.val_cast]
            dsimp only [polyIdx]; rw [dif_neg (by dsimp [v]; omega), heq]
            have hn1 : (n - 2) + 1 = n - 1 := by omega
            let e : Fin ((n - 2) + 1) ≃ Fin (n - 1) := finCongr hn1
            rw [← e.sum_comp, Fin.sum_univ_castSucc, add_comm]
            have hlast : (i_pre (e (Fin.last (n - 2)))).1 = (idx u).1 - (2 * h + S_deg) := by
              dsimp only [i_pre]; rw [dif_neg (by simp [e])]; rfl
            have hsh : ∀ j : Fin (n - 2), (i_pre (e j.castSucc)).1 = (idx ⟨j.1, by omega⟩).1 := fun j => by
              dsimp only [i_pre]; rw [dif_pos (by simp [e, j.2])]; rfl
            rw [hlast]; simp_rw [hsh]; omega
      · rw [if_neg heq, zero_smul, ite_self]
    · rw [if_neg hcond]

private lemma tripling_sum_eq {K : Type u} [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) {h : ℕ} (hh : 0 < h) :
    let u : Fin n := ⟨n - 2, by omega⟩
    let v : Fin n := ⟨n - 1, by omega⟩
    let S_deg : ℕ := ∑ j : Fin (n - 2), (a_sh j - 1)
    let a_3h := triplingExtendLast a_sh (3 * h + S_deg)
    ∀ idx : (∀ d : Fin n, Fin (polyDims a_3h d)),
      (if (idx u).1 < h ∧ (idx v).1 < h + S_deg then
          (if (idx v).1 = (idx u).1 + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1 then (1 : K) else 0) •
            tprod K (fun d => (Pi.single (idx d) (1 : K) : Fin (polyDims a_3h d) → K))
        else 0) +
      (if (h ≤ (idx u).1 ∧ (idx u).1 < 2 * h + S_deg) ∧
          (h + S_deg ≤ (idx v).1 ∧ (idx v).1 < 2 * h + S_deg) then
          (if (idx v).1 = (idx u).1 + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1 then (1 : K) else 0) •
            tprod K (fun d => (Pi.single (idx d) (1 : K) : Fin (polyDims a_3h d) → K))
        else 0) +
      (if 2 * h + S_deg ≤ (idx u).1 ∧ 2 * h + S_deg ≤ (idx v).1 then
          (if (idx v).1 = (idx u).1 + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1 then (1 : K) else 0) •
            tprod K (fun d => (Pi.single (idx d) (1 : K) : Fin (polyDims a_3h d) → K))
        else 0) =
      (if ∑ d : Fin n, triplingW hn3 a_sh h d (idx d) = 0 then
          (if (idx v).1 = (idx u).1 + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1 then (1 : K) else 0) •
            tprod K (fun d => (Pi.single (idx d) (1 : K) : Fin (polyDims a_3h d) → K))
        else 0) := by
  intro u v S_deg a_3h idx
  have huv : u ≠ v := fun heq => by simp only [u, v, Fin.mk.injEq] at heq; omega
  by_cases heq : (idx v).1 = (idx u).1 + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1
  · have hsum_w : ∑ d : Fin n, triplingW hn3 a_sh h d (idx d) =
        triplingW hn3 a_sh h u (idx u) + triplingW hn3 a_sh h v (idx v) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
        ← Finset.add_sum_erase (Finset.univ.erase u) _
          (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
      have hrest : ∑ d ∈ (Finset.univ.erase u).erase v, triplingW hn3 a_sh h d (idx d) = 0 :=
        Finset.sum_eq_zero fun d hd => by
          have hdv' : d ≠ v := Finset.ne_of_mem_erase hd
          have hdu' : d ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hd)
          exact triplingW_ne hn3 a_sh h hdu' hdv' (idx d)
      rw [hrest, add_zero]
    have ht_le : ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1 ≤ S_deg := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hj1 : j.1 < n - 1 := by omega
      have hdim : polyDims a_3h ⟨j.1, by omega⟩ = a_sh j := by
        dsimp [polyDims, a_3h, triplingExtendLast]; rw [dif_pos hj1, if_pos j.2]
      have hlt : (idx ⟨j.1, by omega⟩).1 < a_sh j := (idx ⟨j.1, by omega⟩).2.trans_eq hdim
      omega
    rw [hsum_w, triplingW_u, triplingW_v, if_pos heq, one_smul]
    by_cases h1 : (idx u).1 < h
    · have hv1 : (idx v).1 < h + S_deg := by omega
      have hnot2 : ¬ (h ≤ (idx u).1 ∧ (idx u).1 < 2 * h + S_deg) := by omega
      have hnot3 : ¬ (2 * h + S_deg ≤ (idx u).1) := by omega
      have hv_not : ¬ (h + S_deg ≤ (idx v).1 ∧ (idx v).1 < 2 * h + S_deg) := by omega
      rw [if_pos ⟨h1, hv1⟩, if_neg (fun h' => hnot2 h'.1), if_neg (fun h' => hnot3 h'.1),
        if_neg hnot2, if_neg hv_not]
      simp
    · by_cases h2 : (idx u).1 < 2 * h + S_deg
      · have hu2 : h ≤ (idx u).1 ∧ (idx u).1 < 2 * h + S_deg := ⟨by omega, h2⟩
        have hnot1 : ¬ ((idx u).1 < h ∧ (idx v).1 < h + S_deg) := fun h' => h1 h'.1
        have hnot3 : ¬ (2 * h + S_deg ≤ (idx u).1 ∧ 2 * h + S_deg ≤ (idx v).1) := fun h' => by omega
        by_cases hv2 : h + S_deg ≤ (idx v).1 ∧ (idx v).1 < 2 * h + S_deg
        · have ht1 : (h ≤ (idx u).1 ∧ (idx u).1 < 2 * h + S_deg) ∧
              (h + S_deg ≤ (idx v).1 ∧ (idx v).1 < 2 * h + S_deg) := ⟨hu2, hv2⟩
          rw [if_neg hnot1, if_pos ht1, if_neg hnot3, if_pos hu2, if_pos hv2]
          norm_num
        · have ht1_not : ¬ ((h ≤ (idx u).1 ∧ (idx u).1 < 2 * h + S_deg) ∧
              (h + S_deg ≤ (idx v).1 ∧ (idx v).1 < 2 * h + S_deg)) := fun h' => hv2 h'.2
          rw [if_neg hnot1, if_neg ht1_not, if_neg hnot3, if_pos hu2, if_neg hv2]
          norm_num
      · have hu3 : 2 * h + S_deg ≤ (idx u).1 := by omega
        have hv3 : 2 * h + S_deg ≤ (idx v).1 := by omega
        have hnot1 : ¬ ((idx u).1 < h) := h1
        have hnot2 : ¬ (h ≤ (idx u).1 ∧ (idx u).1 < 2 * h + S_deg) := by omega
        have hv_not : ¬ (h + S_deg ≤ (idx v).1 ∧ (idx v).1 < 2 * h + S_deg) := by omega
        rw [if_neg (fun h' => hnot1 h'.1), if_neg (fun h' => hnot2 h'.1), if_pos ⟨hu3, hv3⟩,
          if_neg hnot2, if_neg hv_not]
        simp
  · simp [if_neg heq]

private noncomputable def triplingBlocks (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (h : ℕ) : Fin 3 → TensorObj K n :=
  ![polyMulTensor K n (triplingExtendLast a_sh h),
    middlePolyBlockObj K hn3 a_sh h,
    polyMulTensor K n (triplingExtendLast a_sh h)]

private lemma tripling_dim_3h_u {n : ℕ} (hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ) (h : ℕ) :
    polyDims (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))) ⟨n - 2, by omega⟩ =
      3 * h + ∑ j : Fin (n - 2), (a_sh j - 1) := by
  have hu1 : (n - 2 : ℕ) < n - 1 := by omega
  have hu2 : ¬ (n - 2 : ℕ) < n - 2 := lt_irrefl _
  dsimp [polyDims, triplingExtendLast]; rw [dif_pos hu1, dif_neg hu2]

private lemma tripling_dim_3h_v {n : ℕ} (hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ) {h : ℕ} (hh : 0 < h) :
    polyDims (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))) ⟨n - 1, by omega⟩ =
      3 * h + 2 * ∑ j : Fin (n - 2), (a_sh j - 1) := by
  have hv1 : ¬ (n - 1 : ℕ) < n - 1 := by omega
  dsimp [polyDims]; rw [dif_neg hv1, tripling_out_dim hn3 a_sh (by omega)]
  omega

private lemma tripling_dim_Ch_u {n : ℕ} (hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ) (h : ℕ) :
    polyDims (triplingExtendLast a_sh h) ⟨n - 2, by omega⟩ = h := by
  have hu1 : (n - 2 : ℕ) < n - 1 := by omega
  have hu2 : ¬ (n - 2 : ℕ) < n - 2 := lt_irrefl _
  dsimp [polyDims, triplingExtendLast]; rw [dif_pos hu1, dif_neg hu2]

private lemma tripling_dim_Ch_v {n : ℕ} (hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ) {h : ℕ} (hh : 0 < h) :
    polyDims (triplingExtendLast a_sh h) ⟨n - 1, by omega⟩ = h + ∑ j : Fin (n - 2), (a_sh j - 1) := by
  have hv1 : ¬ (n - 1 : ℕ) < n - 1 := by omega
  dsimp [polyDims]; rw [dif_neg hv1, tripling_out_dim hn3 a_sh hh, add_comm]

private lemma tripling_dim_Bh_u {n : ℕ} (hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ) (h : ℕ) :
    middlePolyDims hn3 a_sh h ⟨n - 2, by omega⟩ = h + ∑ j : Fin (n - 2), (a_sh j - 1) := by
  have hu2 : ¬ (n - 2 : ℕ) < n - 2 := lt_irrefl _
  dsimp [middlePolyDims]; rw [dif_neg hu2, if_pos rfl]

private lemma tripling_dim_Bh_v {n : ℕ} (hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ) (h : ℕ) :
    middlePolyDims hn3 a_sh h ⟨n - 1, by omega⟩ = h := by
  have hv2 : ¬ (n - 1 : ℕ) < n - 2 := by omega
  have hv3 : (n - 1 : ℕ) ≠ n - 2 := by omega
  dsimp [middlePolyDims]; rw [dif_neg hv2, if_neg hv3]

private lemma tripling_dim_sh_nat {n : ℕ} (hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ) (h : ℕ)
    (r : Fin 3) (d : Fin n) (hd : d.1 < n - 2) :
    polyDims (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))) d =
      match r with
      | ⟨0, _⟩ => polyDims (triplingExtendLast a_sh h) d
      | ⟨1, _⟩ => middlePolyDims hn3 a_sh h d
      | ⟨2, _⟩ => polyDims (triplingExtendLast a_sh h) d := by
  have hd1 : d.1 < n - 1 := by omega
  match r with
  | ⟨0, _⟩ => dsimp [polyDims, triplingExtendLast]; rw [dif_pos hd1, dif_pos hd, dif_pos hd1, dif_pos hd]
  | ⟨1, _⟩ => dsimp [polyDims, triplingExtendLast, middlePolyDims]; rw [dif_pos hd1, dif_pos hd, dif_pos hd]
  | ⟨2, _⟩ => dsimp [polyDims, triplingExtendLast]; rw [dif_pos hd1, dif_pos hd, dif_pos hd1, dif_pos hd]

private def triplingIncSh (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (h : ℕ) (r : Fin 3) (d : Fin n) (hd : d.1 < n - 2) :
    (triplingBlocks K hn3 a_sh h r).V d →ₗ[K] (triplingATgt K hn3 a_sh h).V d :=
  match r with
  | ⟨0, _⟩ =>
    { toFun := fun g col => g (Fin.cast (tripling_dim_sh_nat hn3 a_sh h 0 d hd) col)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  | ⟨1, _⟩ =>
    { toFun := fun g col => g (Fin.cast (tripling_dim_sh_nat hn3 a_sh h 1 d hd) col)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  | ⟨2, _⟩ =>
    { toFun := fun g col => g (Fin.cast (tripling_dim_sh_nat hn3 a_sh h 2 d hd) col)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private def triplingIncU (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (h : ℕ) (r : Fin 3) :
    (triplingBlocks K hn3 a_sh h r).V ⟨n - 2, by omega⟩ →ₗ[K]
      (triplingATgt K hn3 a_sh h).V ⟨n - 2, by omega⟩ :=
  let S_deg := ∑ j : Fin (n - 2), (a_sh j - 1)
  let h3u := tripling_dim_3h_u hn3 a_sh h
  let hCu := tripling_dim_Ch_u hn3 a_sh h
  let hBu := tripling_dim_Bh_u hn3 a_sh h
  match r with
  | ⟨0, _⟩ =>
    { toFun := fun g x =>
        if hx : (Fin.cast h3u x).1 < h then
          g (Fin.cast hCu.symm ⟨(Fin.cast h3u x).1, hx⟩)
        else 0
      map_add' := fun x y => by
        funext col
        change (if hx : (Fin.cast h3u col).1 < h then
            x (Fin.cast hCu.symm ⟨(Fin.cast h3u col).1, hx⟩) +
            y (Fin.cast hCu.symm ⟨(Fin.cast h3u col).1, hx⟩) else 0) =
          (if hx : (Fin.cast h3u col).1 < h then
            x (Fin.cast hCu.symm ⟨(Fin.cast h3u col).1, hx⟩) else 0) +
          (if hx : (Fin.cast h3u col).1 < h then
            y (Fin.cast hCu.symm ⟨(Fin.cast h3u col).1, hx⟩) else 0)
        split_ifs <;> simp
      map_smul' := fun c x => by
        funext col
        change (if hx : (Fin.cast h3u col).1 < h then
            c * x (Fin.cast hCu.symm ⟨(Fin.cast h3u col).1, hx⟩) else 0) =
          c * (if hx : (Fin.cast h3u col).1 < h then
            x (Fin.cast hCu.symm ⟨(Fin.cast h3u col).1, hx⟩) else 0)
        split_ifs <;> simp }
  | ⟨1, _⟩ =>
    { toFun := fun g x =>
        if hx : h ≤ (Fin.cast h3u x).1 ∧ (Fin.cast h3u x).1 < 2 * h + S_deg then
          g (Fin.cast hBu.symm ⟨(Fin.cast h3u x).1 - h, by omega⟩)
        else 0
      map_add' := fun x y => by
        funext col
        change (if hx : h ≤ (Fin.cast h3u col).1 ∧ (Fin.cast h3u col).1 < 2 * h + S_deg then
            x (Fin.cast hBu.symm ⟨(Fin.cast h3u col).1 - h, by omega⟩) +
            y (Fin.cast hBu.symm ⟨(Fin.cast h3u col).1 - h, by omega⟩) else 0) =
          (if hx : h ≤ (Fin.cast h3u col).1 ∧ (Fin.cast h3u col).1 < 2 * h + S_deg then
            x (Fin.cast hBu.symm ⟨(Fin.cast h3u col).1 - h, by omega⟩) else 0) +
          (if hx : h ≤ (Fin.cast h3u col).1 ∧ (Fin.cast h3u col).1 < 2 * h + S_deg then
            y (Fin.cast hBu.symm ⟨(Fin.cast h3u col).1 - h, by omega⟩) else 0)
        split_ifs <;> simp
      map_smul' := fun c x => by
        funext col
        change (if hx : h ≤ (Fin.cast h3u col).1 ∧ (Fin.cast h3u col).1 < 2 * h + S_deg then
            c * x (Fin.cast hBu.symm ⟨(Fin.cast h3u col).1 - h, by omega⟩) else 0) =
          c * (if hx : h ≤ (Fin.cast h3u col).1 ∧ (Fin.cast h3u col).1 < 2 * h + S_deg then
            x (Fin.cast hBu.symm ⟨(Fin.cast h3u col).1 - h, by omega⟩) else 0)
        split_ifs <;> simp }
  | ⟨2, _⟩ =>
    { toFun := fun g x =>
        if hx : 2 * h + S_deg ≤ (Fin.cast h3u x).1 then
          g (Fin.cast hCu.symm ⟨(Fin.cast h3u x).1 - (2 * h + S_deg), by
            have hlt := (Fin.cast h3u x).2; omega⟩)
        else 0
      map_add' := fun x y => by
        funext col
        change (if hx : 2 * h + S_deg ≤ (Fin.cast h3u col).1 then
            x (Fin.cast hCu.symm ⟨(Fin.cast h3u col).1 - (2 * h + S_deg), by
              have hlt := (Fin.cast h3u col).2; omega⟩) +
            y (Fin.cast hCu.symm ⟨(Fin.cast h3u col).1 - (2 * h + S_deg), by
              have hlt := (Fin.cast h3u col).2; omega⟩) else 0) =
          (if hx : 2 * h + S_deg ≤ (Fin.cast h3u col).1 then
            x (Fin.cast hCu.symm ⟨(Fin.cast h3u col).1 - (2 * h + S_deg), by
              have hlt := (Fin.cast h3u col).2; omega⟩) else 0) +
          (if hx : 2 * h + S_deg ≤ (Fin.cast h3u col).1 then
            y (Fin.cast hCu.symm ⟨(Fin.cast h3u col).1 - (2 * h + S_deg), by
              have hlt := (Fin.cast h3u col).2; omega⟩) else 0)
        split_ifs <;> simp
      map_smul' := fun c x => by
        funext col
        change (if hx : 2 * h + S_deg ≤ (Fin.cast h3u col).1 then
            c * x (Fin.cast hCu.symm ⟨(Fin.cast h3u col).1 - (2 * h + S_deg), by
              have hlt := (Fin.cast h3u col).2; omega⟩) else 0) =
          c * (if hx : 2 * h + S_deg ≤ (Fin.cast h3u col).1 then
            x (Fin.cast hCu.symm ⟨(Fin.cast h3u col).1 - (2 * h + S_deg), by
              have hlt := (Fin.cast h3u col).2; omega⟩) else 0)
        split_ifs <;> simp }

private def triplingProjU (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (h : ℕ) (r : Fin 3) :
    (triplingATgt K hn3 a_sh h).V ⟨n - 2, by omega⟩ →ₗ[K]
      (triplingBlocks K hn3 a_sh h r).V ⟨n - 2, by omega⟩ :=
  let S_deg := ∑ j : Fin (n - 2), (a_sh j - 1)
  let h3u := tripling_dim_3h_u hn3 a_sh h
  let hCu := tripling_dim_Ch_u hn3 a_sh h
  let hBu := tripling_dim_Bh_u hn3 a_sh h
  match r with
  | ⟨0, _⟩ =>
    { toFun := fun g j =>
        g (Fin.cast h3u.symm ⟨(Fin.cast hCu j).1, by
          have := (Fin.cast hCu j).2; omega⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  | ⟨1, _⟩ =>
    { toFun := fun g j =>
        g (Fin.cast h3u.symm ⟨h + (Fin.cast hBu j).1, by
          have := (Fin.cast hBu j).2; omega⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  | ⟨2, _⟩ =>
    { toFun := fun g j =>
        g (Fin.cast h3u.symm ⟨(2 * h + S_deg) + (Fin.cast hCu j).1, by
          have := (Fin.cast hCu j).2; omega⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private def triplingIncV (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) {h : ℕ} (hh : 0 < h) (r : Fin 3) :
    (triplingBlocks K hn3 a_sh h r).V ⟨n - 1, by omega⟩ →ₗ[K]
      (triplingATgt K hn3 a_sh h).V ⟨n - 1, by omega⟩ :=
  let S_deg := ∑ j : Fin (n - 2), (a_sh j - 1)
  let h3v := tripling_dim_3h_v hn3 a_sh hh
  let hCv := tripling_dim_Ch_v hn3 a_sh hh
  let hBv := tripling_dim_Bh_v hn3 a_sh h
  match r with
  | ⟨0, _⟩ =>
    { toFun := fun g x =>
        if hx : (Fin.cast h3v x).1 < h + S_deg then
          g (Fin.cast hCv.symm ⟨(Fin.cast h3v x).1, hx⟩)
        else 0
      map_add' := fun x y => by
        funext col
        change (if hx : (Fin.cast h3v col).1 < h + S_deg then
            x (Fin.cast hCv.symm ⟨(Fin.cast h3v col).1, hx⟩) +
            y (Fin.cast hCv.symm ⟨(Fin.cast h3v col).1, hx⟩) else 0) =
          (if hx : (Fin.cast h3v col).1 < h + S_deg then
            x (Fin.cast hCv.symm ⟨(Fin.cast h3v col).1, hx⟩) else 0) +
          (if hx : (Fin.cast h3v col).1 < h + S_deg then
            y (Fin.cast hCv.symm ⟨(Fin.cast h3v col).1, hx⟩) else 0)
        split_ifs <;> simp
      map_smul' := fun c x => by
        funext col
        change (if hx : (Fin.cast h3v col).1 < h + S_deg then
            c * x (Fin.cast hCv.symm ⟨(Fin.cast h3v col).1, hx⟩) else 0) =
          c * (if hx : (Fin.cast h3v col).1 < h + S_deg then
            x (Fin.cast hCv.symm ⟨(Fin.cast h3v col).1, hx⟩) else 0)
        split_ifs <;> simp }
  | ⟨1, _⟩ =>
    { toFun := fun g x =>
        if hx : h + S_deg ≤ (Fin.cast h3v x).1 ∧ (Fin.cast h3v x).1 < 2 * h + S_deg then
          g (Fin.cast hBv.symm ⟨(Fin.cast h3v x).1 - (h + S_deg), by omega⟩)
        else 0
      map_add' := fun x y => by
        funext col
        change (if hx : h + S_deg ≤ (Fin.cast h3v col).1 ∧ (Fin.cast h3v col).1 < 2 * h + S_deg then
            x (Fin.cast hBv.symm ⟨(Fin.cast h3v col).1 - (h + S_deg), by omega⟩) +
            y (Fin.cast hBv.symm ⟨(Fin.cast h3v col).1 - (h + S_deg), by omega⟩) else 0) =
          (if hx : h + S_deg ≤ (Fin.cast h3v col).1 ∧ (Fin.cast h3v col).1 < 2 * h + S_deg then
            x (Fin.cast hBv.symm ⟨(Fin.cast h3v col).1 - (h + S_deg), by omega⟩) else 0) +
          (if hx : h + S_deg ≤ (Fin.cast h3v col).1 ∧ (Fin.cast h3v col).1 < 2 * h + S_deg then
            y (Fin.cast hBv.symm ⟨(Fin.cast h3v col).1 - (h + S_deg), by omega⟩) else 0)
        split_ifs <;> simp
      map_smul' := fun c x => by
        funext col
        change (if hx : h + S_deg ≤ (Fin.cast h3v col).1 ∧ (Fin.cast h3v col).1 < 2 * h + S_deg then
            c * x (Fin.cast hBv.symm ⟨(Fin.cast h3v col).1 - (h + S_deg), by omega⟩) else 0) =
          c * (if hx : h + S_deg ≤ (Fin.cast h3v col).1 ∧ (Fin.cast h3v col).1 < 2 * h + S_deg then
            x (Fin.cast hBv.symm ⟨(Fin.cast h3v col).1 - (h + S_deg), by omega⟩) else 0)
        split_ifs <;> simp }
  | ⟨2, _⟩ =>
    { toFun := fun g x =>
        if hx : 2 * h + S_deg ≤ (Fin.cast h3v x).1 then
          g (Fin.cast hCv.symm ⟨(Fin.cast h3v x).1 - (2 * h + S_deg), by
            have hlt := (Fin.cast h3v x).2; omega⟩)
        else 0
      map_add' := fun x y => by
        funext col
        change (if hx : 2 * h + S_deg ≤ (Fin.cast h3v col).1 then
            x (Fin.cast hCv.symm ⟨(Fin.cast h3v col).1 - (2 * h + S_deg), by
              have hlt := (Fin.cast h3v col).2; omega⟩) +
            y (Fin.cast hCv.symm ⟨(Fin.cast h3v col).1 - (2 * h + S_deg), by
              have hlt := (Fin.cast h3v col).2; omega⟩) else 0) =
          (if hx : 2 * h + S_deg ≤ (Fin.cast h3v col).1 then
            x (Fin.cast hCv.symm ⟨(Fin.cast h3v col).1 - (2 * h + S_deg), by
              have hlt := (Fin.cast h3v col).2; omega⟩) else 0) +
          (if hx : 2 * h + S_deg ≤ (Fin.cast h3v col).1 then
            y (Fin.cast hCv.symm ⟨(Fin.cast h3v col).1 - (2 * h + S_deg), by
              have hlt := (Fin.cast h3v col).2; omega⟩) else 0)
        split_ifs <;> simp
      map_smul' := fun c x => by
        funext col
        change (if hx : 2 * h + S_deg ≤ (Fin.cast h3v col).1 then
            c * x (Fin.cast hCv.symm ⟨(Fin.cast h3v col).1 - (2 * h + S_deg), by
              have hlt := (Fin.cast h3v col).2; omega⟩) else 0) =
          c * (if hx : 2 * h + S_deg ≤ (Fin.cast h3v col).1 then
            x (Fin.cast hCv.symm ⟨(Fin.cast h3v col).1 - (2 * h + S_deg), by
              have hlt := (Fin.cast h3v col).2; omega⟩) else 0)
        split_ifs <;> simp }

private def triplingProjV (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) {h : ℕ} (hh : 0 < h) (r : Fin 3) :
    (triplingATgt K hn3 a_sh h).V ⟨n - 1, by omega⟩ →ₗ[K]
      (triplingBlocks K hn3 a_sh h r).V ⟨n - 1, by omega⟩ :=
  let S_deg := ∑ j : Fin (n - 2), (a_sh j - 1)
  let h3v := tripling_dim_3h_v hn3 a_sh hh
  let hCv := tripling_dim_Ch_v hn3 a_sh hh
  let hBv := tripling_dim_Bh_v hn3 a_sh h
  match r with
  | ⟨0, _⟩ =>
    { toFun := fun g j =>
        g (Fin.cast h3v.symm ⟨(Fin.cast hCv j).1, by
          have := (Fin.cast hCv j).2; omega⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  | ⟨1, _⟩ =>
    { toFun := fun g j =>
        g (Fin.cast h3v.symm ⟨(h + S_deg) + (Fin.cast hBv j).1, by
          have := (Fin.cast hBv j).2; omega⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  | ⟨2, _⟩ =>
    { toFun := fun g j =>
        g (Fin.cast h3v.symm ⟨(2 * h + S_deg) + (Fin.cast hCv j).1, by
          have := (Fin.cast hCv j).2; omega⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private def triplingGAl (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) {h : ℕ} (hh : 0 < h) (r : Fin 3) (d : Fin n) :
    (triplingBlocks K hn3 a_sh h r).V d →ₗ[K] (triplingATgt K hn3 a_sh h).V d :=
  let u : Fin n := ⟨n - 2, by omega⟩
  let v : Fin n := ⟨n - 1, by omega⟩
  if hd : d.1 < n - 2 then triplingIncSh K hn3 a_sh h r d hd
  else if hdu : d = u then hdu ▸ triplingIncU K hn3 a_sh h r
  else
    have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun heq => hdu (Fin.ext heq); dsimp [v]; omega)
    hdv ▸ triplingIncV K hn3 a_sh hh r

private lemma tripling_sh_bij (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) {h : ℕ} (hh : 0 < h) (r : Fin 3) (d : Fin n) (hd : d.1 < n - 2) :
    Function.Bijective (triplingGAl K hn3 a_sh hh r d) := by
  dsimp only [triplingGAl]; rw [dif_pos hd]
  match r with
  | ⟨0, _⟩ =>
    constructor
    · intro x y heq; funext j
      have h1 := congrFun heq (Fin.cast (tripling_dim_sh_nat hn3 a_sh h 0 d hd).symm j)
      dsimp only [triplingIncSh] at h1
      erw [LinearMap.coe_mk, AddHom.coe_mk] at h1
      simpa only [Fin.cast_cast, Fin.cast_eq_self] using h1
    · intro y; refine ⟨fun j => y (Fin.cast (tripling_dim_sh_nat hn3 a_sh h 0 d hd).symm j), funext fun j => ?_⟩
      dsimp only [triplingIncSh]
      erw [LinearMap.coe_mk, AddHom.coe_mk]
      simp only [Fin.cast_cast, Fin.cast_eq_self]
  | ⟨1, _⟩ =>
    constructor
    · intro x y heq; funext j
      have h1 := congrFun heq (Fin.cast (tripling_dim_sh_nat hn3 a_sh h 1 d hd).symm j)
      dsimp only [triplingIncSh] at h1
      erw [LinearMap.coe_mk, AddHom.coe_mk] at h1
      simpa only [Fin.cast_cast, Fin.cast_eq_self] using h1
    · intro y; refine ⟨fun j => y (Fin.cast (tripling_dim_sh_nat hn3 a_sh h 1 d hd).symm j), funext fun j => ?_⟩
      dsimp only [triplingIncSh]
      erw [LinearMap.coe_mk, AddHom.coe_mk]
      simp only [Fin.cast_cast, Fin.cast_eq_self]
  | ⟨2, _⟩ =>
    constructor
    · intro x y heq; funext j
      have h1 := congrFun heq (Fin.cast (tripling_dim_sh_nat hn3 a_sh h 2 d hd).symm j)
      dsimp only [triplingIncSh] at h1
      erw [LinearMap.coe_mk, AddHom.coe_mk] at h1
      simpa only [Fin.cast_cast, Fin.cast_eq_self] using h1
    · intro y; refine ⟨fun j => y (Fin.cast (tripling_dim_sh_nat hn3 a_sh h 2 d hd).symm j), funext fun j => ?_⟩
      dsimp only [triplingIncSh]
      erw [LinearMap.coe_mk, AddHom.coe_mk]
      simp only [Fin.cast_cast, Fin.cast_eq_self]

private lemma tripling_iSup_u (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) {h : ℕ} (hh : 0 < h) :
    (∀ r : Fin 3, Function.Injective (triplingGAl K hn3 a_sh hh r ⟨n - 2, by omega⟩)) ∧
    iSupIndep (fun r : Fin 3 =>
      LinearMap.range (triplingGAl K hn3 a_sh hh r ⟨n - 2, by omega⟩)) := by
  let S_deg := ∑ j : Fin (n - 2), (a_sh j - 1)
  let hCu := tripling_dim_Ch_u hn3 a_sh h
  let hBu := tripling_dim_Bh_u hn3 a_sh h
  refine GTCP35.iSupIndep_of_proj (fun r => triplingGAl K hn3 a_sh hh r ⟨n - 2, by omega⟩)
    (triplingProjU K hn3 a_sh h) fun r₁ r₂ x => ?_
  have hg_u : ∀ r : Fin 3, triplingGAl K hn3 a_sh hh r ⟨n - 2, by omega⟩ =
      triplingIncU K hn3 a_sh h r := fun r => by
    dsimp only [triplingGAl]; rw [dif_neg (by omega), dif_pos rfl]
  rw [hg_u r₁]
  match r₁, r₂ with
  | ⟨0, _⟩, ⟨0, _⟩ =>
    rw [dif_pos rfl]; funext j
    change (if hx : (Fin.cast hCu j).1 < h then x (Fin.cast hCu.symm ⟨(Fin.cast hCu j).1, hx⟩) else 0) = x j
    rw [dif_pos (by exact (Fin.cast hCu j).2)]
    rfl
  | ⟨0, _⟩, ⟨1, _⟩ =>
    rw [dif_neg (fun h => by cases h)]; funext j
    change (if hx : h + (Fin.cast hBu j).1 < h then x (Fin.cast hCu.symm ⟨h + (Fin.cast hBu j).1, hx⟩) else 0) = 0
    rw [dif_neg (by omega)]
  | ⟨0, _⟩, ⟨2, _⟩ =>
    rw [dif_neg (fun h => by cases h)]; funext j
    change (if hx : (2 * h + S_deg) + (Fin.cast hCu j).1 < h then
      x (Fin.cast hCu.symm ⟨(2 * h + S_deg) + (Fin.cast hCu j).1, hx⟩) else 0) = 0
    rw [dif_neg (by omega)]
  | ⟨1, _⟩, ⟨0, _⟩ =>
    rw [dif_neg (fun h => by cases h)]; funext j
    change (if hx : h ≤ (Fin.cast hCu j).1 ∧ (Fin.cast hCu j).1 < 2 * h + S_deg then
      x (Fin.cast hBu.symm ⟨(Fin.cast hCu j).1 - h, by omega⟩) else 0) = 0
    rw [dif_neg (by have := (Fin.cast hCu j).2; omega)]
  | ⟨1, _⟩, ⟨1, _⟩ =>
    rw [dif_pos rfl]; funext j
    change (if hx : h ≤ h + (Fin.cast hBu j).1 ∧ h + (Fin.cast hBu j).1 < 2 * h + S_deg then
      x (Fin.cast hBu.symm ⟨(h + (Fin.cast hBu j).1) - h, by omega⟩) else 0) = x j
    rw [dif_pos (by have := (Fin.cast hBu j).2; omega)]
    congr 1; ext; simp only [Fin.val_cast]; omega
  | ⟨1, _⟩, ⟨2, _⟩ =>
    rw [dif_neg (fun h => by cases h)]; funext j
    change (if hx : h ≤ (2 * h + S_deg) + (Fin.cast hCu j).1 ∧
        (2 * h + S_deg) + (Fin.cast hCu j).1 < 2 * h + S_deg then
      x (Fin.cast hBu.symm ⟨((2 * h + S_deg) + (Fin.cast hCu j).1) - h, by omega⟩) else 0) = 0
    rw [dif_neg (by omega)]
  | ⟨2, _⟩, ⟨0, _⟩ =>
    rw [dif_neg (fun h => by cases h)]; funext j
    change (if hx : 2 * h + S_deg ≤ (Fin.cast hCu j).1 then
      x (Fin.cast hCu.symm ⟨(Fin.cast hCu j).1 - (2 * h + S_deg), by
        have hlt := (Fin.cast hCu j).2; omega⟩) else 0) = 0
    rw [dif_neg (by have := (Fin.cast hCu j).2; omega)]
  | ⟨2, _⟩, ⟨1, _⟩ =>
    rw [dif_neg (fun h => by cases h)]; funext j
    change (if hx : 2 * h + S_deg ≤ h + (Fin.cast hBu j).1 then
      x (Fin.cast hCu.symm ⟨(h + (Fin.cast hBu j).1) - (2 * h + S_deg), by
        have hlt := (Fin.cast hBu j).2; omega⟩) else 0) = 0
    rw [dif_neg (by have := (Fin.cast hBu j).2; omega)]
  | ⟨2, _⟩, ⟨2, _⟩ =>
    rw [dif_pos rfl]; funext j
    change (if hx : 2 * h + S_deg ≤ (2 * h + S_deg) + (Fin.cast hCu j).1 then
      x (Fin.cast hCu.symm ⟨((2 * h + S_deg) + (Fin.cast hCu j).1) - (2 * h + S_deg), by
        have hlt := (Fin.cast hCu j).2; omega⟩) else 0) = x j
    rw [dif_pos (by omega)]
    congr 1; ext; simp only [Fin.val_cast]; omega

private lemma tripling_iSup_v (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) {h : ℕ} (hh : 0 < h) :
    (∀ r : Fin 3, Function.Injective (triplingGAl K hn3 a_sh hh r ⟨n - 1, by omega⟩)) ∧
    iSupIndep (fun r : Fin 3 =>
      LinearMap.range (triplingGAl K hn3 a_sh hh r ⟨n - 1, by omega⟩)) := by
  let S_deg := ∑ j : Fin (n - 2), (a_sh j - 1)
  let hCv := tripling_dim_Ch_v hn3 a_sh hh
  let hBv := tripling_dim_Bh_v hn3 a_sh h
  have huv : (⟨n - 2, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun heq => by
    simp only [Fin.mk.injEq] at heq; omega
  refine GTCP35.iSupIndep_of_proj (fun r => triplingGAl K hn3 a_sh hh r ⟨n - 1, by omega⟩)
    (triplingProjV K hn3 a_sh hh) fun r₁ r₂ x => ?_
  have hg_v : ∀ r : Fin 3, triplingGAl K hn3 a_sh hh r ⟨n - 1, by omega⟩ =
      triplingIncV K hn3 a_sh hh r := fun r => by
    dsimp only [triplingGAl]; rw [dif_neg (by omega), dif_neg huv.symm]
  rw [hg_v r₁]
  match r₁, r₂ with
  | ⟨0, _⟩, ⟨0, _⟩ =>
    rw [dif_pos rfl]; funext j
    change (if hx : (Fin.cast hCv j).1 < h + S_deg then
      x (Fin.cast hCv.symm ⟨(Fin.cast hCv j).1, hx⟩) else 0) = x j
    rw [dif_pos (by exact (Fin.cast hCv j).2)]
    rfl
  | ⟨0, _⟩, ⟨1, _⟩ =>
    rw [dif_neg (fun h => by cases h)]; funext j
    change (if hx : (h + S_deg) + (Fin.cast hBv j).1 < h + S_deg then
      x (Fin.cast hCv.symm ⟨(h + S_deg) + (Fin.cast hBv j).1, hx⟩) else 0) = 0
    rw [dif_neg (by omega)]
  | ⟨0, _⟩, ⟨2, _⟩ =>
    rw [dif_neg (fun h => by cases h)]; funext j
    change (if hx : (2 * h + S_deg) + (Fin.cast hCv j).1 < h + S_deg then
      x (Fin.cast hCv.symm ⟨(2 * h + S_deg) + (Fin.cast hCv j).1, hx⟩) else 0) = 0
    rw [dif_neg (by omega)]
  | ⟨1, _⟩, ⟨0, _⟩ =>
    rw [dif_neg (fun h => by cases h)]; funext j
    change (if hx : h + S_deg ≤ (Fin.cast hCv j).1 ∧ (Fin.cast hCv j).1 < 2 * h + S_deg then
      x (Fin.cast hBv.symm ⟨(Fin.cast hCv j).1 - (h + S_deg), by omega⟩) else 0) = 0
    rw [dif_neg (by have := (Fin.cast hCv j).2; omega)]
  | ⟨1, _⟩, ⟨1, _⟩ =>
    rw [dif_pos rfl]; funext j
    change (if hx : h + S_deg ≤ (h + S_deg) + (Fin.cast hBv j).1 ∧
        (h + S_deg) + (Fin.cast hBv j).1 < 2 * h + S_deg then
      x (Fin.cast hBv.symm ⟨((h + S_deg) + (Fin.cast hBv j).1) - (h + S_deg), by omega⟩) else 0) = x j
    rw [dif_pos (by have := (Fin.cast hBv j).2; omega)]
    congr 1; ext; simp only [Fin.val_cast]; omega
  | ⟨1, _⟩, ⟨2, _⟩ =>
    rw [dif_neg (fun h => by cases h)]; funext j
    change (if hx : h + S_deg ≤ (2 * h + S_deg) + (Fin.cast hCv j).1 ∧
        (2 * h + S_deg) + (Fin.cast hCv j).1 < 2 * h + S_deg then
      x (Fin.cast hBv.symm ⟨((2 * h + S_deg) + (Fin.cast hCv j).1) - (h + S_deg), by omega⟩) else 0) = 0
    rw [dif_neg (by omega)]
  | ⟨2, _⟩, ⟨0, _⟩ =>
    rw [dif_neg (fun h => by cases h)]; funext j
    change (if hx : 2 * h + S_deg ≤ (Fin.cast hCv j).1 then
      x (Fin.cast hCv.symm ⟨(Fin.cast hCv j).1 - (2 * h + S_deg), by
        have hlt := (Fin.cast hCv j).2; omega⟩) else 0) = 0
    rw [dif_neg (by have := (Fin.cast hCv j).2; omega)]
  | ⟨2, _⟩, ⟨1, _⟩ =>
    rw [dif_neg (fun h => by cases h)]; funext j
    change (if hx : 2 * h + S_deg ≤ (h + S_deg) + (Fin.cast hBv j).1 then
      x (Fin.cast hCv.symm ⟨((h + S_deg) + (Fin.cast hBv j).1) - (2 * h + S_deg), by
        have hlt := (Fin.cast hBv j).2; omega⟩) else 0) = 0
    rw [dif_neg (by have := (Fin.cast hBv j).2; omega)]
  | ⟨2, _⟩, ⟨2, _⟩ =>
    rw [dif_pos rfl]; funext j
    change (if hx : 2 * h + S_deg ≤ (2 * h + S_deg) + (Fin.cast hCv j).1 then
      x (Fin.cast hCv.symm ⟨((2 * h + S_deg) + (Fin.cast hCv j).1) - (2 * h + S_deg), by
        have hlt := (Fin.cast hCv j).2; omega⟩) else 0) = x j
    rw [dif_pos (by omega)]
    congr 1; ext; simp only [Fin.val_cast]; omega

private lemma lem_tripling_degeneration {K : Type u} [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (_ha_sh : ∀ j, 0 < a_sh j) {h : ℕ} (hh : 0 < h) :
    let S_deg : ℕ := ∑ j : Fin (n - 2), (a_sh j - 1)
    let blocks := triplingBlocks K hn3 a_sh h
    ∃ A_tgt : TensorObj K n,
      IsAlignedPartialSum A_tgt blocks ∧
      Degenerates A_tgt (polyMulTensor K n (triplingExtendLast a_sh (3 * h + S_deg))) := by
  intro S_deg blocks
  let u : Fin n := ⟨n - 2, by omega⟩
  let v : Fin n := ⟨n - 1, by omega⟩
  have huv : u ≠ v := fun heq => by simp only [u, v, Fin.mk.injEq] at heq; omega
  let a_3h := triplingExtendLast a_sh (3 * h + S_deg)
  let A_tgt := triplingATgt K hn3 a_sh h
  have hdeg : Degenerates A_tgt (polyMulTensor K n a_3h) :=
    tripling_tgt_degenerates K hn3 a_sh hh
  let g_al := triplingGAl K hn3 a_sh hh
  have halign : IsAlignedPartialSum A_tgt blocks := by
    refine ⟨g_al, tripling_sh_bij K hn3 a_sh hh, ?_, ?_⟩
    · intro d hd
      rcases eq_or_lt_of_le hd with hdu_val | hdv_val
      · have hdu : d = u := Fin.ext (by dsimp [u]; omega)
        subst hdu
        exact tripling_iSup_u K hn3 a_sh hh
      · have hdv : d = v := Fin.ext (by have := d.2; dsimp [v]; omega)
        subst hdv
        exact tripling_iSup_v K hn3 a_sh hh
    · change (triplingATgt K hn3 a_sh h).t = _
      rw [Fin.sum_univ_three]
      have hterm0 : PiTensorProduct.map (g_al 0) (blocks 0).t =
          ∑ idx : (∀ d : Fin n, Fin (polyDims a_3h d)),
            if (idx u).1 < h ∧ (idx v).1 < h + S_deg then
              (if (idx v).1 = (idx u).1 + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1 then (1 : K) else 0) •
                tprod K (fun d => (Pi.single (idx d) (1 : K) : Fin (polyDims a_3h d) → K))
            else 0 := by
        refine tripling_term0 hn3 a_sh hh (g_al 0)
          (fun d hd g col => by dsimp only [g_al, triplingGAl]; rw [dif_pos hd]; rfl)
          (fun g col => by
            dsimp only [g_al, triplingGAl]; rw [dif_neg (by omega), dif_pos rfl]
            change (if hx : col.1 < h then g (Fin.cast _ ⟨col.1, hx⟩) else 0) = _
            rfl)
          (fun g col => by
            dsimp only [g_al, triplingGAl]; rw [dif_neg (by omega), dif_neg huv.symm]
            change (if hx : col.1 < h + S_deg then g (Fin.cast _ ⟨col.1, hx⟩) else 0) = _
            rfl)
      have hterm1 : PiTensorProduct.map (g_al 1) (blocks 1).t =
          ∑ idx : (∀ d : Fin n, Fin (polyDims a_3h d)),
            if (h ≤ (idx u).1 ∧ (idx u).1 < 2 * h + S_deg) ∧
               (h + S_deg ≤ (idx v).1 ∧ (idx v).1 < 2 * h + S_deg) then
              (if (idx v).1 = (idx u).1 + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1 then (1 : K) else 0) •
                tprod K (fun d => (Pi.single (idx d) (1 : K) : Fin (polyDims a_3h d) → K))
            else 0 := by
        refine tripling_term1 hn3 a_sh hh (g_al 1)
          (fun d hd g col => by dsimp only [g_al, triplingGAl]; rw [dif_pos hd]; rfl)
          (fun g col => by
            dsimp only [g_al, triplingGAl]; rw [dif_neg (by omega), dif_pos rfl]
            change (if hx : h ≤ col.1 ∧ col.1 < 2 * h + S_deg then g (Fin.cast _ ⟨col.1 - h, by omega⟩) else 0) = _
            rfl)
          (fun g col => by
            dsimp only [g_al, triplingGAl]; rw [dif_neg (by omega), dif_neg huv.symm]
            change (if hx : h + S_deg ≤ col.1 ∧ col.1 < 2 * h + S_deg then
              g (Fin.cast _ ⟨col.1 - (h + S_deg), by omega⟩) else 0) = _
            rfl)
      have hterm2 : PiTensorProduct.map (g_al 2) (blocks 2).t =
          ∑ idx : (∀ d : Fin n, Fin (polyDims a_3h d)),
            if 2 * h + S_deg ≤ (idx u).1 ∧ 2 * h + S_deg ≤ (idx v).1 then
              (if (idx v).1 = (idx u).1 + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1 then (1 : K) else 0) •
                tprod K (fun d => (Pi.single (idx d) (1 : K) : Fin (polyDims a_3h d) → K))
            else 0 := by
        refine tripling_term2 hn3 a_sh hh (g_al 2)
          (fun d hd g col => by dsimp only [g_al, triplingGAl]; rw [dif_pos hd]; rfl)
          (fun g col => by
            dsimp only [g_al, triplingGAl]; rw [dif_neg (by omega), dif_pos rfl]
            have h3u := tripling_dim_3h_u hn3 a_sh h
            change (if hx : 2 * h + S_deg ≤ col.1 then
              g (Fin.cast _ ⟨col.1 - (2 * h + S_deg), by
                have hlt := Nat.lt_of_lt_of_eq col.2 h3u; omega⟩) else 0) = _
            rfl)
          (fun g col => by
            dsimp only [g_al, triplingGAl]; rw [dif_neg (by omega), dif_neg huv.symm]
            have h3v := tripling_dim_3h_v hn3 a_sh hh
            change (if hx : 2 * h + S_deg ≤ col.1 then
              g (Fin.cast _ ⟨col.1 - (2 * h + S_deg), by
                have hlt := Nat.lt_of_lt_of_eq col.2 h3v; omega⟩) else 0) = _
            rfl)
      change _ = (PiTensorProduct.map (g_al 0) (blocks 0).t : PiTensorProduct K (fun d => Fin (polyDims a_3h d) → K)) +
          PiTensorProduct.map (g_al 1) (blocks 1).t + PiTensorProduct.map (g_al 2) (blocks 2).t
      rw [hterm0, hterm1, hterm2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun idx _ => (tripling_sum_eq hn3 a_sh hh idx).symm
  exact ⟨A_tgt, halign, hdeg⟩

theorem lem_tripling {K : Type u} [Field K] {n : ℕ} (hn : 1 < n) (hn3 : 3 ≤ n)
    (φ : Spec K n hn) :
    ∀ (j : Fin (n - 1)) (a : Fin (n - 1) → ℕ), (∀ i, 0 < a i) → ∀ h : ℕ, 0 < h →
      3 * profile φ (Function.update a j h) ≤
        profile φ (Function.update a j (3 * h + ∑ i ∈ Finset.univ.erase j, (a i - 1))) := by
  intro j a ha h hh
  obtain ⟨hpos_prof, hsym_prof, _, _⟩ := lem_profile_basic hn hn3 φ
  let j_last : Fin (n - 1) := ⟨n - 2, by omega⟩
  let σ : Equiv.Perm (Fin (n - 1)) := Equiv.swap j j_last
  let a_sh : Fin (n - 2) → ℕ := fun i => a (σ ⟨i.1, by omega⟩)
  have ha_sh : ∀ i, 0 < a_sh i := fun i => ha _
  set S_deg : ℕ := ∑ i : Fin (n - 2), (a_sh i - 1)
  have hext : ∀ x : ℕ, 0 < x → ∀ k, 0 < triplingExtendLast a_sh x k := fun x hx k => by
    dsimp [triplingExtendLast]; split_ifs with hk
    · exact ha_sh ⟨k.1, hk⟩
    · exact hx
  have hupd_eq : ∀ x : ℕ, triplingExtendLast a_sh x = (Function.update a j x) ∘ σ := fun x => by
    funext k
    dsimp [triplingExtendLast, a_sh, Function.comp_apply]
    split_ifs with hk
    · have hk_ne : k ≠ j_last := fun h' => by
        have hv := congrArg Fin.val h'; dsimp [j_last] at hv; omega
      have hσk_ne : σ k ≠ j :=
        fun h' => hk_ne (σ.injective (h'.trans (Equiv.swap_apply_right j j_last).symm))
      rw [Function.update_of_ne hσk_ne]
    · have hk_eq : k = j_last := Fin.ext (by have := k.2; dsimp [j_last]; omega)
      subst hk_eq
      dsimp [σ]
      rw [Equiv.swap_apply_right, Function.update_self]
  have hS_eq : S_deg = ∑ i ∈ Finset.univ.erase j, (a i - 1) := by
    dsimp [S_deg, a_sh]
    let shIn : Fin (n - 2) ↪ Fin (n - 1) := ⟨fun i => σ ⟨i.1, by omega⟩,
      fun i₁ i₂ h' => Fin.ext (by simpa using congrArg Fin.val (σ.injective h'))⟩
    have hmap_eq : Finset.univ.map shIn = Finset.univ.erase j := by
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, true_and, shIn, Finset.mem_erase]
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨fun heq => ?_, trivial⟩
        have h1 := σ.injective (heq.trans (Equiv.swap_apply_right j j_last).symm)
        have hv := congrArg Fin.val h1; dsimp [j_last] at hv; omega
      · rintro ⟨hx_ne, _⟩
        have hσx_ne : σ.symm x ≠ j_last := by
          intro h1
          have h2 := congrArg σ h1
          rw [σ.apply_symm_apply] at h2
          dsimp [σ] at h2
          rw [Equiv.swap_apply_right] at h2
          exact hx_ne h2
        have hlt : (σ.symm x).1 < n - 2 := by
          have := (σ.symm x).2
          have hne_v : (σ.symm x).1 ≠ n - 2 := fun h' => hσx_ne (Fin.ext h')
          omega
        refine ⟨⟨(σ.symm x).1, hlt⟩, ?_⟩
        change σ ⟨(σ.symm x).1, by omega⟩ = x
        have hcast : (⟨(σ.symm x).1, by omega⟩ : Fin (n - 1)) = σ.symm x := Fin.ext rfl
        rw [hcast, σ.apply_symm_apply]
    rw [← hmap_eq, Finset.sum_map]
    rfl
  obtain ⟨A_tgt, halign_A, hdeg⟩ := lem_tripling_degeneration (K := K) hn3 a_sh ha_sh hh
  let u : Fin n := ⟨n - 2, by omega⟩
  let v : Fin n := ⟨n - 1, by omega⟩
  have huv : u ≠ v := fun h' => by
    have := congrArg Fin.val h'; dsimp [u, v] at this; omega
  let C_h := polyMulTensor K n (triplingExtendLast a_sh h)
  let B_h := middlePolyBlockObj K hn3 a_sh h
  let blocks : Fin 3 → TensorObj K n := ![C_h, B_h, C_h]
  have hblocks_nz : ∀ i : Fin 3, (blocks i).t ≠ 0 := fun i => by
    fin_cases i
    · exact polyMulTensor_ne_zero hn _ (hext h hh)
    · exact middlePolyBlockObj_ne_zero hn3 a_sh ha_sh hh
    · exact polyMulTensor_ne_zero hn _ (hext h hh)
  let θ : Fin 3 → ℝ := fun _ => (1 / 3 : ℝ)
  have hθ_nn : ∀ i : Fin 3, 0 ≤ θ i := fun _ => by norm_num
  have hθ_sum : ∑ i : Fin 3, θ i = 1 := by simp [θ]
  have hB_iso := middlePolyBlockObj_isomorphic (K := K) hn3 a_sh hh
  have hper_π : ∀ π : Equiv.Perm (Fin n),
      (3 : ℝ) ^ specWeight (permuteSpectralPoint φ π) u v *
        (permuteSpectralPoint φ π (TensorQ.toQ C_h)) ^ (2 / 3 : ℝ) *
        (permuteSpectralPoint φ (π * Equiv.swap u v) (TensorQ.toQ C_h)) ^ (1 / 3 : ℝ) ≤
      permuteSpectralPoint φ π (TensorQ.toQ (polyMulTensor K n (triplingExtendLast a_sh (3 * h + S_deg)))) := fun π => by
    have hent := GTCP35.corollary_3_5 hn (by omega : 1 ≤ 3) A_tgt blocks halign_A hblocks_nz
      (permuteSpectralPoint φ π) θ hθ_nn hθ_sum
    have hent_sum : ∑ i : Fin 3, Real.negMulLog (θ i) = Real.log 3 := by
      rw [Fin.sum_univ_three]
      dsimp [θ, Real.negMulLog]
      rw [Real.log_div one_ne_zero (by norm_num : (3 : ℝ) ≠ 0), Real.log_one, zero_sub]
      ring
    have hexp3 : Real.exp (specWeight (permuteSpectralPoint φ π) u v * ∑ i : Fin 3, Real.negMulLog (θ i)) =
        (3 : ℝ) ^ specWeight (permuteSpectralPoint φ π) u v := by
      rw [hent_sum, mul_comm, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hB_val : permuteSpectralPoint φ π (TensorQ.toQ B_h) =
        permuteSpectralPoint φ (π * Equiv.swap u v) (TensorQ.toQ C_h) := by
      have hisoQ : TensorQ.toQ B_h = TensorQ.toQ (TensorObj.permObj (Equiv.swap u v) C_h) :=
        Quotient.sound hB_iso
      rw [hisoQ, permuteSpectralPoint_toQ, permuteSpectralPoint_toQ]
      congr 1
      exact Quotient.sound (permObj_comp_iso π (Equiv.swap u v) C_h)
    have hprod3 : ∏ r : Fin 3, (permuteSpectralPoint φ π (TensorQ.toQ (blocks r))) ^ θ r =
        (permuteSpectralPoint φ π (TensorQ.toQ C_h)) ^ (2 / 3 : ℝ) *
        (permuteSpectralPoint φ (π * Equiv.swap u v) (TensorQ.toQ C_h)) ^ (1 / 3 : ℝ) := by
      rw [Fin.prod_univ_three]
      dsimp [blocks, θ]
      rw [hB_val]
      have hCh_nn : 0 ≤ permuteSpectralPoint φ π (TensorQ.toQ C_h) :=
        MME.AsymptoticSpectrumPoint.nonneg _ _
      by_cases h0 : permuteSpectralPoint φ π (TensorQ.toQ C_h) = 0
      · rw [h0, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0),
          Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)]
        ring
      · have hCh_pos : 0 < permuteSpectralPoint φ π (TensorQ.toQ C_h) :=
          lt_of_le_of_ne hCh_nn (Ne.symm h0)
        calc (permuteSpectralPoint φ π (TensorQ.toQ C_h)) ^ (1 / 3 : ℝ) *
              (permuteSpectralPoint φ (π * Equiv.swap u v) (TensorQ.toQ C_h)) ^ (1 / 3 : ℝ) *
              (permuteSpectralPoint φ π (TensorQ.toQ C_h)) ^ (1 / 3 : ℝ)
            = ((permuteSpectralPoint φ π (TensorQ.toQ C_h)) ^ (1 / 3 : ℝ) *
                (permuteSpectralPoint φ π (TensorQ.toQ C_h)) ^ (1 / 3 : ℝ)) *
                (permuteSpectralPoint φ (π * Equiv.swap u v) (TensorQ.toQ C_h)) ^ (1 / 3 : ℝ) := by ring
          _ = (permuteSpectralPoint φ π (TensorQ.toQ C_h)) ^ (2 / 3 : ℝ) *
                (permuteSpectralPoint φ (π * Equiv.swap u v) (TensorQ.toQ C_h)) ^ (1 / 3 : ℝ) := by
              rw [← Real.rpow_add hCh_pos]; norm_num
    rw [hexp3, hprod3, ← mul_assoc] at hent
    exact hent.trans (GTCP34Sol.degenerates_spec_le hn hdeg (permuteSpectralPoint φ π))
  have ht_pos : 0 < tPhi φ := tPhi_pos hn hn3 φ
  have hnf_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  set inv_nt : ℝ := 1 / ((n.factorial : ℝ) * tPhi φ)
  have hinv_pos : 0 < inv_nt := by dsimp [inv_nt]; positivity
  have hprod_le :
      (∏ π : Equiv.Perm (Fin n),
        (3 : ℝ) ^ specWeight (permuteSpectralPoint φ π) u v *
          (permuteSpectralPoint φ π (TensorQ.toQ C_h)) ^ (2 / 3 : ℝ) *
          (permuteSpectralPoint φ (π * Equiv.swap u v) (TensorQ.toQ C_h)) ^ (1 / 3 : ℝ)) ^ inv_nt ≤
      profile φ (triplingExtendLast a_sh (3 * h + S_deg)) := by
    change _ ≤ (∏ π : Equiv.Perm (Fin n),
        φ (TensorQ.toQ (TensorObj.permObj π (polyMulTensor K n (triplingExtendLast a_sh (3 * h + S_deg)))))) ^ inv_nt
    have hrhs_rew : ∀ π : Equiv.Perm (Fin n),
        φ (TensorQ.toQ (TensorObj.permObj π (polyMulTensor K n (triplingExtendLast a_sh (3 * h + S_deg))))) =
        permuteSpectralPoint φ π (TensorQ.toQ (polyMulTensor K n (triplingExtendLast a_sh (3 * h + S_deg)))) :=
      fun π => (permuteSpectralPoint_toQ φ π _).symm
    simp_rw [hrhs_rew]
    refine Real.rpow_le_rpow (Finset.prod_nonneg fun π _ => ?_)
      (Finset.prod_le_prod (fun π _ => ?_) (fun π _ => hper_π π)) hinv_pos.le
    · exact mul_nonneg (mul_nonneg (by positivity)
        (Real.rpow_nonneg (MME.AsymptoticSpectrumPoint.nonneg _ _) _))
        (Real.rpow_nonneg (MME.AsymptoticSpectrumPoint.nonneg _ _) _)
    · exact mul_nonneg (mul_nonneg (by positivity)
        (Real.rpow_nonneg (MME.AsymptoticSpectrumPoint.nonneg _ _) _))
        (Real.rpow_nonneg (MME.AsymptoticSpectrumPoint.nonneg _ _) _)
  have hprod_swap :
      (∏ π : Equiv.Perm (Fin n),
        permuteSpectralPoint φ (π * Equiv.swap u v) (TensorQ.toQ C_h)) =
      ∏ π : Equiv.Perm (Fin n), permuteSpectralPoint φ π (TensorQ.toQ C_h) :=
    Fintype.prod_equiv (Equiv.mulRight (Equiv.swap u v))
      (fun π => permuteSpectralPoint φ (π * Equiv.swap u v) (TensorQ.toQ C_h))
      (fun π => permuteSpectralPoint φ π (TensorQ.toQ C_h)) fun _ => rfl
  have hLHS_eq :
      (∏ π : Equiv.Perm (Fin n),
        (3 : ℝ) ^ specWeight (permuteSpectralPoint φ π) u v *
          (permuteSpectralPoint φ π (TensorQ.toQ C_h)) ^ (2 / 3 : ℝ) *
          (permuteSpectralPoint φ (π * Equiv.swap u v) (TensorQ.toQ C_h)) ^ (1 / 3 : ℝ)) ^ inv_nt =
      3 * profile φ (triplingExtendLast a_sh h) := by
    set P_prod := ∏ π : Equiv.Perm (Fin n), permuteSpectralPoint φ π (TensorQ.toQ C_h)
    have hP_pos : 0 < P_prod := Finset.prod_pos fun π _ => by
      have hge := spec_apply_ge_one_of_t_ne_zero (K := K) hn φ (TensorObj.permObj π C_h) (fun h0 => by
        apply polyMulTensor_ne_zero (K := K) hn _ (hext h hh)
        have hre := congrArg (PiTensorProduct.reindex K C_h.V π).symm h0
        simpa using hre)
      rw [← permuteSpectralPoint_toQ] at hge
      linarith
    have hrpow_nn : ∀ t : ℝ, ∀ f : Equiv.Perm (Fin n) → ℝ, (∀ π, 0 ≤ f π) →
        0 ≤ ∏ π : Equiv.Perm (Fin n), (f π) ^ t :=
      fun t f hf => Finset.prod_nonneg fun π _ => Real.rpow_nonneg (hf π) t
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Real.finsetProd_rpow Finset.univ _
        (fun π _ => MME.AsymptoticSpectrumPoint.nonneg _ _) _,
      Real.finsetProd_rpow Finset.univ _
        (fun π _ => MME.AsymptoticSpectrumPoint.nonneg _ _) _,
      hprod_swap]
    change ((∏ π : Equiv.Perm (Fin n), (3 : ℝ) ^ specWeight (permuteSpectralPoint φ π) u v) *
        P_prod ^ (2 / 3 : ℝ) * P_prod ^ (1 / 3 : ℝ)) ^ inv_nt = _
    have hcomb : P_prod ^ (2 / 3 : ℝ) * P_prod ^ (1 / 3 : ℝ) = P_prod := by
      rw [← Real.rpow_add hP_pos]; norm_num
    rw [mul_assoc, hcomb, ← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 3),
      sum_perm_specWeight hn hn3 φ huv,
      Real.mul_rpow (by positivity) hP_pos.le,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      mul_one_div_cancel (mul_pos hnf_pos ht_pos).ne', Real.rpow_one]
    congr 1
  rw [hLHS_eq] at hprod_le
  have hsym_x : ∀ x : ℕ, 0 < x →
      profile φ (triplingExtendLast a_sh x) = profile φ (Function.update a j x) := fun x hx => by
    rw [hupd_eq x]
    exact hsym_prof σ (Function.update a j x) fun k => by
      by_cases hk : k = j
      · subst hk; rw [Function.update_self]; exact hx
      · rw [Function.update_of_ne hk]; exact ha k
  rw [hsym_x h hh, hsym_x (3 * h + S_deg) (by omega), hS_eq] at hprod_le
  exact hprod_le

end GTCP48


namespace GTCP410

open MME GraphTensorCP

/-! ### 1. Diagonal Growth (`lem_diagonal_growth`) -/

private lemma choose_two_mul_two (n : ℕ) : n.choose 2 * 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · have hdvd : 2 ∣ n * (n - 1) := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) _
    exact Nat.div_mul_cancel hdvd
  · have hn1 : (n - 1) % 2 = 0 := by omega
    have hdvd : 2 ∣ n * (n - 1) := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hn1) _
    exact Nat.div_mul_cancel hdvd

lemma lem_diagonal_growth {n : ℕ} (hn3 : 3 ≤ n)
    (F_prof : (Fin (n - 1) → ℕ) → ℝ)
    (hpos : ∀ a : Fin (n - 1) → ℕ, (∀ j, 0 < a j) → 0 < F_prof a)
    (_hsym : ∀ (a : Fin (n - 1) → ℕ) (σ : Equiv.Perm (Fin (n - 1))),
      (∀ j, 0 < a j) → F_prof (a ∘ σ) = F_prof a)
    (hone : F_prof (fun _ => 1) = 1)
    (hconc : ∀ (a : Fin (n - 1) → ℕ) (j : Fin (n - 1)),
      (∀ k, 0 < a k) → 2 ≤ a j →
      F_prof (Function.update a j (a j + 1)) + F_prof (Function.update a j (a j - 1)) ≤
        2 * F_prof a)
    (htrip : ∀ (a : Fin (n - 1) → ℕ) (j : Fin (n - 1)),
      (∀ k, 0 < a k) →
      3 * F_prof a ≤
        F_prof (Function.update a j (3 * a j + ∑ k ∈ Finset.univ.erase j, (a k - 1)))) :
    ∀ {a : ℕ}, 0 < a →
      (a : ℝ) ^ (2 * ((n - 1 : ℕ) : ℝ) / (n : ℝ)) ≤ F_prof (fun _ => a) := by
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hdiag_step : ∀ a : ℕ, 1 ≤ a →
      (1 + 2 / ((n : ℝ) * (a : ℝ))) ^ (n - 1) * F_prof (fun _ => a) ≤
        F_prof (fun _ => a + 1) := by
    intro a ha
    let stepVec : ℕ → Fin (n - 1) → ℕ := fun t k => if k.1 < t then a + 1 else a
    have hstep_pos : ∀ t k, 0 < stepVec t k := fun t k => by dsimp [stepVec]; split_ifs <;> omega
    have hstep_0 : stepVec 0 = (fun _ => a) := by funext k; simp [stepVec]
    have hstep_end : stepVec (n - 1) = (fun _ => a + 1) := by funext k; simp [stepVec, k.2]
    have hcoord_step : ∀ j : Fin (n - 1),
        (1 + 2 / ((n : ℝ) * (a : ℝ))) * F_prof (stepVec j.1) ≤ F_prof (stepVec (j.1 + 1)) := by
      intro j
      let f : ℕ → ℝ := fun b => F_prof (Function.update (stepVec j.1) j b)
      have hf_a : f a = F_prof (stepVec j.1) := by
        dsimp [f]; congr 1; funext k
        by_cases hk : k = j
        · subst hk; simp [stepVec]
        · simp [Function.update, hk]
      have hf_a1 : f (a + 1) = F_prof (stepVec (j.1 + 1)) := by
        dsimp [f]; congr 1; funext k
        by_cases hk : k = j
        · subst hk; simp [stepVec]
        · simp only [Function.update_of_ne hk, stepVec]
          have hiff : (k.1 < j.1) ↔ (k.1 < j.1 + 1) := by
            have hne_v : k.1 ≠ j.1 := Fin.val_ne_of_ne hk
            omega
          by_cases hlt : k.1 < j.1
          · rw [if_pos hlt, if_pos (hiff.mp hlt)]
          · rw [if_neg hlt, if_neg (mt hiff.mpr hlt)]
      have hf_diff_anti : ∀ h : ℕ, 2 ≤ h → f (h + 1) - f h ≤ f h - f (h - 1) := by
        intro h hh2
        let base := Function.update (stepVec j.1) j h
        have hbase_pos : ∀ k, 0 < base k := fun k => by
          by_cases hk : k = j
          · subst hk; simp [base]; omega
          · simp [base, hk, hstep_pos]
        have hbj : 2 ≤ base j := by simp [base, hh2]
        have hc := hconc base j hbase_pos hbj
        have hu1 : Function.update base j (base j + 1) =
            Function.update (stepVec j.1) j (h + 1) := by simp [base]
        have hu2 : Function.update base j (base j - 1) =
            Function.update (stepVec j.1) j (h - 1) := by simp [base]
        rw [hu1, hu2] at hc
        dsimp [f]
        linarith
      have hf_step_le : ∀ m : ℕ, f (a + m + 1) - f (a + m) ≤ f (a + 1) - f a := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have hanti := hf_diff_anti (a + m + 1) (by omega)
          have hsub : a + m + 1 - 1 = a + m := by omega
          rw [hsub] at hanti
          have hadd : a + (m + 1) + 1 = a + m + 1 + 1 := by omega
          have hadd2 : a + (m + 1) = a + m + 1 := by omega
          rw [hadd, hadd2]
          linarith
      have hf_tele : ∀ M : ℕ, f (a + M) - f a ≤ (M : ℝ) * (f (a + 1) - f a) := by
        intro M
        induction M with
        | zero => simp
        | succ M ih =>
          have h1 := hf_step_le M
          rw [← Nat.add_assoc]
          push_cast
          linarith
      set S_j : ℕ := ∑ k ∈ Finset.univ.erase j, (stepVec j.1 k - 1)
      have hSj_le : S_j ≤ (n - 2) * a := by
        have hle_each : ∀ k ∈ Finset.univ.erase j, stepVec j.1 k - 1 ≤ a := by
          intro k _; dsimp [stepVec]; split_ifs <;> omega
        calc S_j ≤ ∑ _k ∈ Finset.univ.erase j, a := Finset.sum_le_sum hle_each
          _ = (n - 2) * a := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
              Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            have : n - 1 - 1 = n - 2 := by omega
            rw [this]
      have htr := htrip (stepVec j.1) j (hstep_pos j.1)
      have hsj_eq : stepVec j.1 j = a := by simp [stepVec]
      rw [hsj_eq] at htr
      change 3 * F_prof (stepVec j.1) ≤ f (3 * a + S_j) at htr
      have h3a_eq : 3 * a + S_j = a + (2 * a + S_j) := by omega
      have htele := hf_tele (2 * a + S_j)
      rw [← h3a_eq, hf_a, hf_a1] at htele
      have h2f_le : 2 * F_prof (stepVec j.1) ≤ ((2 * a + S_j : ℕ) : ℝ) *
          (F_prof (stepVec (j.1 + 1)) - F_prof (stepVec j.1)) := by linarith
      have hdiff_nn : 0 ≤ F_prof (stepVec (j.1 + 1)) - F_prof (stepVec j.1) := by
        have hpos_f := hpos (stepVec j.1) (hstep_pos j.1)
        have hpos_M : (0 : ℝ) < ((2 * a + S_j : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < 2 * a + S_j)
        by_contra hneg
        push Not at hneg
        have : ((2 * a + S_j : ℕ) : ℝ) * (F_prof (stepVec (j.1 + 1)) - F_prof (stepVec j.1)) < 0 :=
          mul_neg_of_pos_of_neg hpos_M hneg
        linarith
      have hlen_le : ((2 * a + S_j : ℕ) : ℝ) ≤ (n : ℝ) * (a : ℝ) := by
        have hnat : 2 * a + S_j ≤ n * a := by
          have : 2 * a + (n - 2) * a = n * a := by
            have hn2 : 2 + (n - 2) = n := by omega
            calc 2 * a + (n - 2) * a = (2 + (n - 2)) * a := (add_mul _ _ _).symm
              _ = n * a := by rw [hn2]
          omega
        exact_mod_cast hnat
      have h2f_na : 2 * F_prof (stepVec j.1) ≤ ((n : ℝ) * (a : ℝ)) *
          (F_prof (stepVec (j.1 + 1)) - F_prof (stepVec j.1)) :=
        h2f_le.trans (mul_le_mul_of_nonneg_right hlen_le hdiff_nn)
      have hna_pos : 0 < (n : ℝ) * (a : ℝ) := mul_pos hnR_pos (by exact_mod_cast ha)
      have hdiv_step : 2 * F_prof (stepVec j.1) / ((n : ℝ) * (a : ℝ)) ≤
          F_prof (stepVec (j.1 + 1)) - F_prof (stepVec j.1) :=
        (div_le_iff₀ hna_pos).mpr (by linarith)
      rw [add_mul, one_mul, div_mul_eq_mul_div]
      linarith
    have hiter : ∀ t ≤ n - 1,
        (1 + 2 / ((n : ℝ) * (a : ℝ))) ^ t * F_prof (stepVec 0) ≤ F_prof (stepVec t) := by
      intro t ht
      induction t with
      | zero => simp
      | succ t ih =>
        have h1 := ih (by omega)
        have h2 := hcoord_step ⟨t, ht⟩
        rw [pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2
    have hfinal := hiter (n - 1) le_rfl
    rwa [hstep_0, hstep_end] at hfinal
  have hbern : ∀ a : ℕ, 1 ≤ a →
      (((a + 1 : ℕ) : ℝ) / (a : ℝ)) ^ (2 * ((n - 1 : ℕ) : ℝ) / (n : ℝ)) ≤
        (1 + 2 / ((n : ℝ) * (a : ℝ))) ^ (n - 1) := by
    intro a ha
    have haR_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    set x : ℝ := 2 / ((n : ℝ) * (a : ℝ))
    have hx_pos : 0 < x := by dsimp [x]; positivity
    have hpow_n : (((a + 1 : ℕ) : ℝ) / (a : ℝ)) ^ 2 ≤ (1 + x) ^ n := by
      have hbinom := add_pow x 1 n
      have hsub : ({0, 1, 2} : Finset ℕ) ⊆ Finset.range (n + 1) := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rw [Finset.mem_range]
        rcases hk with rfl | rfl | rfl <;> omega
      have hge3 := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun k => x ^ k * (1 : ℝ) ^ (n - k) * (n.choose k : ℝ))
        hsub fun k _ _ => by positivity
      rw [← hbinom, add_comm x 1, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton] at hge3
      simp only [pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_one,
        Nat.choose_one_right] at hge3
      have hch2 : x ^ 2 * (n.choose 2 : ℝ) = (2 * ((n - 1 : ℕ) : ℝ) / (n : ℝ)) / (a : ℝ) ^ 2 := by
        have hR2 : (n.choose 2 : ℝ) * 2 = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
          exact_mod_cast choose_two_mul_two n
        dsimp [x]
        field_simp [hnR_pos.ne', haR_pos.ne']
        nlinarith
      have hnx : x * (n : ℝ) = 2 / (a : ℝ) := by
        dsimp [x]; field_simp [hnR_pos.ne', haR_pos.ne']
      rw [hnx, hch2] at hge3
      have hge_one : 1 ≤ 2 * ((n - 1 : ℕ) : ℝ) / (n : ℝ) := by
        rw [one_le_div hnR_pos]
        have : n ≤ 2 * (n - 1) := by omega
        exact_mod_cast this
      have h1a2 : 1 / (a : ℝ) ^ 2 ≤ (2 * ((n - 1 : ℕ) : ℝ) / (n : ℝ)) / (a : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hge_one (sq_nonneg _)
      have hexpand : (((a + 1 : ℕ) : ℝ) / (a : ℝ)) ^ 2 =
          1 + 2 / (a : ℝ) + 1 / (a : ℝ) ^ 2 := by
        push_cast; field_simp [haR_pos.ne']; ring
      linarith
    have hpow_nm1 : ((((a + 1 : ℕ) : ℝ) / (a : ℝ)) ^ 2) ^ (n - 1) ≤ ((1 + x) ^ n) ^ (n - 1) :=
      pow_le_pow_left₀ (by positivity) hpow_n (n - 1)
    have hrpow := Real.rpow_le_rpow (by positivity) hpow_nm1 (inv_nonneg.mpr hnR_pos.le)
    have hrpow' : ((((a + 1 : ℕ) : ℝ) / (a : ℝ)) ^ (2 * (n - 1))) ^ (n : ℝ)⁻¹ ≤
        (((1 + x) ^ (n - 1)) ^ n) ^ (n : ℝ)⁻¹ := by
      have h1 : ((((a + 1 : ℕ) : ℝ) / (a : ℝ)) ^ 2) ^ (n - 1) =
          (((a + 1 : ℕ) : ℝ) / (a : ℝ)) ^ (2 * (n - 1)) := (pow_mul _ 2 (n - 1)).symm
      have h2 : ((1 + x) ^ n) ^ (n - 1) = ((1 + x) ^ (n - 1)) ^ n := by
        rw [← pow_mul, ← pow_mul, mul_comm]
      rwa [h1, h2] at hrpow
    rw [Real.pow_rpow_inv_natCast (by positivity) (by omega),
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hrpow'
    convert hrpow' using 2
    push_cast; ring
  intro A hA
  induction A, hA using Nat.le_induction with
  | base => simp [hone]
  | succ a ha ih =>
    set α : ℝ := 2 * ((n - 1 : ℕ) : ℝ) / (n : ℝ)
    have h1 := hbern a ha
    have h2 := hdiag_step a ha
    have haR_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    calc ((a + 1 : ℕ) : ℝ) ^ α
        = (((a + 1 : ℕ) : ℝ) / (a : ℝ)) ^ α * (a : ℝ) ^ α := by
          rw [← Real.mul_rpow (by positivity) haR_pos.le, div_mul_cancel₀ _ haR_pos.ne']
      _ ≤ (1 + 2 / ((n : ℝ) * (a : ℝ))) ^ (n - 1) * F_prof (fun _ => a) :=
          mul_le_mul h1 ih (by positivity) (by positivity)
      _ ≤ F_prof (fun _ => a + 1) := h2

/-! ### 2. Lower Bound on `tensorAsymptoticRank (wt K (graphDim ⊤ 2))` via Flattening -/

private lemma flatteningRank_oneObj {K : Type u} [Field K] {d : ℕ} (σ : Split (Fin d)) :
    flatteningRank σ (TensorObj.oneObj (K := K) (d := d)) = 1 := by
  have heq : (TensorObj.diagObj K d 1).Restrict TensorObj.oneObj ∧
      (TensorObj.oneObj (K := K) (d := d)).Restrict (TensorObj.diagObj K d 1) := by
    constructor
    · let g₁ : ∀ _ : Fin d, K →ₗ[K] (Fin 1 → K) := fun _ =>
        { toFun := fun c _ => c, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      refine ⟨g₁, ?_⟩
      have ht : PiTensorProduct.map g₁ (tprod K fun _ => (1 : K)) =
          tprod K fun _ => (Pi.single 0 (1 : K) : Fin 1 → K) := by
        rw [PiTensorProduct.map_tprod]
        congr 1; funext _; funext i; simp [g₁, Fin.fin_one_eq_zero i]
      have hdt : (TensorObj.diagObj K d 1).t =
          tprod K fun _ => (Pi.single 0 (1 : K) : Fin 1 → K) :=
        Fin.sum_univ_one (fun j => tprod K fun _ => (Pi.single j (1 : K) : Fin 1 → K))
      rw [hdt]
      exact ht
    · let g₂ : ∀ _ : Fin d, (Fin 1 → K) →ₗ[K] K := fun _ =>
        { toFun := fun v => v 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      refine ⟨g₂, ?_⟩
      have ht : PiTensorProduct.map g₂ (tprod K fun _ => (Pi.single 0 (1 : K) : Fin 1 → K)) =
          tprod K fun _ => (1 : K) := by
        rw [PiTensorProduct.map_tprod]; rfl
      have hdt : (TensorObj.diagObj K d 1).t =
          tprod K fun _ => (Pi.single 0 (1 : K) : Fin 1 → K) :=
        Fin.sum_univ_one (fun j => tprod K fun _ => (Pi.single j (1 : K) : Fin 1 → K))
      rw [hdt]
      exact ht
  exact le_antisymm
    ((flatteningRank_mono σ heq.2).trans_eq (flatteningRank_diag σ 1))
    ((flatteningRank_diag σ 1).symm.trans_le (flatteningRank_mono σ heq.1))

open scoped Classical in
private lemma wt_completeGraph_lower_bound {K : Type u} [Field K] {n : ℕ} (hn : 2 ≤ n) :
    (2 : ℝ) ^ (n ^ 2 / 4 : ℕ) ≤
      MME.tensorAsymptoticRank (wt K (graphDim (⊤ : SimpleGraph (Fin n)) 2)) ∧
    ((n ^ 2 / 4 : ℕ) : ℝ) ≤
      Real.logb 2 (MME.tensorAsymptoticRank (wt K (graphDim (⊤ : SimpleGraph (Fin n)) 2))) := by
  set Q := graphDim (⊤ : SimpleGraph (Fin n)) 2
  set X := wt K Q
  let S₀ : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.1 < n / 2
  have hS₀_card : S₀.card = n / 2 := by
    let embHalf : Fin (n / 2) ↪ Fin n :=
      { toFun := fun i : Fin (n / 2) => (⟨i.1, by omega⟩ : Fin n)
        inj' := fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h) }
    have heq_s : S₀ = Finset.univ.map embHalf := by
      ext x
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, embHalf]
      exact ⟨fun hx => ⟨⟨x.1, hx⟩, Fin.ext rfl⟩, by rintro ⟨i, rfl⟩; exact i.2⟩
    rw [heq_s, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hS₀_ne : S₀.Nonempty := Finset.card_pos.mp (by rw [hS₀_card]; omega)
  have hS₀c_ne : S₀ᶜ.Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_compl, Fintype.card_fin, hS₀_card]; omega)
  let σ₀ : Split (Fin n) := ⟨S₀, hS₀_ne, hS₀c_ne⟩
  have hSc_card : (Sc σ₀).card = n - n / 2 := by
    change S₀ᶜ.card = n - n / 2
    rw [Finset.card_compl, Fintype.card_fin, hS₀_card]
  have hcard_prod : σ₀.S.card * (Sc σ₀).card = n ^ 2 / 4 := by
    change S₀.card * (Sc σ₀).card = n ^ 2 / 4
    rw [hS₀_card, hSc_card]
    have hmod := Nat.div_add_mod n 2
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1 <;>
      (set m := n / 2; have hn_eq : n = 2 * m + n % 2 := hmod.symm)
    · rw [h0] at hn_eq
      have hsq : n ^ 2 = 4 * m ^ 2 := by rw [hn_eq]; ring
      rw [hsq, show n - m = m by omega, sq, Nat.mul_div_right _ (by decide)]
    · rw [h1] at hn_eq
      have hsq : n ^ 2 = 4 * (m * (m + 1)) + 1 := by rw [hn_eq]; ring
      rw [hsq, show n - m = m + 1 by omega]
      omega
  have hQ_pos : ∀ a b : Fin n, 0 < Q a b := fun a b => by
    dsimp [Q, graphDim]; split_ifs <;> omega
  let bV : ∀ v : Fin n, Module.Basis ((j : Fin n) → Fin (Q v j)) K (X.V v) :=
    fun v => Pi.basisFun K ((j : Fin n) → Fin (Q v j))
  let bS : Module.Basis (∀ i : σ₀.S, (j : Fin n) → Fin (Q i.1 j)) K
      (PiTensorProduct K (fun i : σ₀.S => X.V i)) :=
    Basis.piTensorProduct (fun i : σ₀.S => bV i.1)
  let bSc : Module.Basis (∀ i : Sc σ₀, (j : Fin n) → Fin (Q i.1 j)) K
      (PiTensorProduct K (fun i : Sc σ₀ => X.V i)) :=
    Basis.piTensorProduct (fun i : Sc σ₀ => bV i.1)
  let Symm := Finset.univ.filter
    (fun lab : (i : Fin n) → (j : Fin n) → Fin (Q i j) => IsSymmLabel lab)
  have hsplit_X : splitTensorEquiv σ₀ X.t =
      ∑ lab ∈ Symm, (bS (fun i : σ₀.S => lab i.1)) ⊗ₜ[K] (bSc (fun i : Sc σ₀ => lab i.1)) := by
    have hXt : X.t = ∑ lab ∈ Symm, tprod K (fun v => (Pi.single (lab v) (1 : K) : X.V v)) := rfl
    rw [hXt]
    erw [map_sum]
    refine Finset.sum_congr rfl fun lab _ => ?_
    erw [splitTensorEquiv_tprod]
    congr 1
    · dsimp [bS]; erw [Basis.piTensorProduct_apply]
      congr 1; funext s; exact (Pi.basisFun_apply K _ (lab s.1)).symm
    · dsimp [bSc]; erw [Basis.piTensorProduct_apply]
      congr 1; funext s; exact (Pi.basisFun_apply K _ (lab s.1)).symm
  have hflat_apply : ∀ f : Module.Dual K (PiTensorProduct K (fun i : σ₀.S => X.V i)),
      flatteningMap σ₀ X f =
        ∑ lab ∈ Symm, f (bS (fun i : σ₀.S => lab i.1)) • bSc (fun i : Sc σ₀ => lab i.1) := by
    intro f
    unfold flatteningMap
    rw [hsplit_X, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun lab _ => ?_
    rw [tensorToDualHom_tmul]
  let Cross := σ₀.S → Sc σ₀ → Fin 2
  have hCross_card : Fintype.card Cross = 2 ^ (n ^ 2 / 4) := by
    dsimp [Cross]
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe,
      ← Nat.pow_mul, mul_comm (Sc σ₀).card σ₀.S.card, hcard_prod]
  let labC : Cross → (i : Fin n) → (j : Fin n) → Fin (Q i j) := fun c i j =>
    if hi : i ∈ S₀ then
      if hj : j ∈ S₀ then ⟨0, hQ_pos i j⟩
      else
        have hne : i ≠ j := fun h => hj (h ▸ hi)
        Fin.cast (by dsimp [Q, graphDim]; simp [hne] : 2 = Q i j)
          (c ⟨i, hi⟩ ⟨j, Finset.mem_compl.mpr hj⟩)
    else
      if hj : j ∈ S₀ then
        have hne : i ≠ j := fun h => hi (h ▸ hj)
        Fin.cast (by dsimp [Q, graphDim]; simp [hne] : 2 = Q i j)
          (c ⟨j, hj⟩ ⟨i, Finset.mem_compl.mpr hi⟩)
      else ⟨0, hQ_pos i j⟩
  have hlabC_symm : ∀ c : Cross, labC c ∈ Symm := by
    intro c
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j => ?_⟩
    dsimp [labC]
    by_cases hi : i ∈ S₀ <;> by_cases hj : j ∈ S₀
    · simp [hi, hj]
    · rw [dif_pos hi, dif_neg hj, dif_neg hj, dif_pos hi]; rfl
    · rw [dif_neg hi, dif_pos hj, dif_pos hj, dif_neg hi]; rfl
    · simp [hi, hj]
  let vec : Cross → LinearMap.range (flatteningMap σ₀ X) := fun c =>
    ⟨flatteningMap σ₀ X (bS.coord (fun i : σ₀.S => labC c i.1)),
      ⟨bS.coord (fun i : σ₀.S => labC c i.1), rfl⟩⟩
  have hvec_ortho : ∀ c c' : Cross,
      bSc.coord (fun i : Sc σ₀ => labC c' i.1) (vec c).1 = if c = c' then (1 : K) else 0 := by
    intro c c'
    change bSc.coord (fun i : Sc σ₀ => labC c' i.1)
      (flatteningMap σ₀ X (bS.coord (fun i : σ₀.S => labC c i.1))) = _
    rw [hflat_apply, map_sum]
    have hterm : ∀ lab : (i : Fin n) → (j : Fin n) → Fin (Q i j),
        bSc.coord (fun i : Sc σ₀ => labC c' i.1)
          (bS.coord (fun i : σ₀.S => labC c i.1) (bS (fun i : σ₀.S => lab i.1)) •
            bSc (fun i : Sc σ₀ => lab i.1)) =
        (if (fun i : σ₀.S => lab i.1) = (fun i : σ₀.S => labC c i.1) then (1 : K) else 0) *
          (if (fun i : Sc σ₀ => lab i.1) = (fun i : Sc σ₀ => labC c' i.1) then (1 : K) else 0) := by
      intro lab
      rw [map_smul, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp_rw [hterm]
    by_cases hcc' : c = c'
    · subst hcc'
      rw [if_pos rfl, Finset.sum_eq_single (labC c)]
      · simp
      · intro lab hlab hne
        have hij : ∃ i j : Fin n, lab i j ≠ labC c i j := by
          by_contra hall; push Not at hall
          exact hne (funext fun i => funext fun j => hall i j)
        obtain ⟨i, j, hij⟩ := hij
        by_cases hi : i ∈ S₀
        · have hneS : (fun s : σ₀.S => lab s.1) ≠ (fun s : σ₀.S => labC c s.1) := fun h =>
            hij (congrFun (congrFun h ⟨i, hi⟩) j)
          simp [hneS]
        · have hneSc : (fun s : Sc σ₀ => lab s.1) ≠ (fun s : Sc σ₀ => labC c s.1) := fun h =>
            hij (congrFun (congrFun h ⟨i, Finset.mem_compl.mpr hi⟩) j)
          simp [hneSc]
      · intro hnot; exact absurd (hlabC_symm c) hnot
    · rw [if_neg hcc']
      refine Finset.sum_eq_zero fun lab hlab => ?_
      have hsymm : IsSymmLabel lab := (Finset.mem_filter.mp hlab).2
      by_cases h1 : (fun i : σ₀.S => lab i.1) = (fun i : σ₀.S => labC c i.1)
      · by_cases h2 : (fun i : Sc σ₀ => lab i.1) = (fun i : Sc σ₀ => labC c' i.1)
        · exfalso; apply hcc'; funext i j
          have hi : i.1 ∈ S₀ := i.2
          have hj : j.1 ∉ S₀ := Finset.mem_compl.mp j.2
          have hv1 : (lab i.1 j.1 : ℕ) = (c i j : ℕ) := by
            have := congrArg Fin.val (congrFun (congrFun h1 i) j.1)
            dsimp [labC] at this
            rw [dif_pos hi, dif_neg hj] at this
            simpa using this
          have hv2 : (lab j.1 i.1 : ℕ) = (c' i j : ℕ) := by
            have := congrArg Fin.val (congrFun (congrFun h2 j) i.1)
            dsimp [labC] at this
            rw [dif_neg hj, dif_pos hi] at this
            simpa using this
          exact Fin.ext (hv1.symm.trans ((hsymm i.1 j.1).trans hv2))
        · simp [h2]
      · simp [h1]
  have hvec_li : LinearIndependent K vec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg c'
    have hval : ∑ c : Cross, g c • (vec c).1 = 0 := by
      have hsub := congrArg Subtype.val hg
      simpa [AddSubmonoidClass.coe_finsetSum] using hsub
    have happ := congrArg (bSc.coord (fun i : Sc σ₀ => labC c' i.1)) hval
    rw [map_sum, map_zero] at happ
    simp_rw [map_smul, hvec_ortho, smul_eq_mul] at happ
    simp only [mul_ite, mul_one, mul_zero] at happ
    rw [Finset.sum_eq_single c'] at happ
    · simpa using happ
    · intro x _ hx; simp [hx]
    · intro hnot; exact absurd (Finset.mem_univ c') hnot
  have : ∀ i : Sc σ₀, Module.Finite K (X.V i) := fun i => inferInstance
  have : FiniteDimensional K (PiTensorProduct K (fun i : Sc σ₀ => X.V i)) :=
    Module.Finite.of_basis bSc
  have hflat_ge : 2 ^ (n ^ 2 / 4) ≤ flatteningRank σ₀ X := by
    unfold flatteningRank
    rw [← hCross_card]
    exact hvec_li.fintype_card_le_finrank
  have hflat_pow : ∀ M : ℕ, 1 ≤ M → flatteningRank σ₀ (X.kronPow M) = (flatteningRank σ₀ X) ^ M := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base =>
      rw [TensorObj.kronPow, TensorObj.kronPow, GTCP34Sol.flatteningRank_kron,
        flatteningRank_oneObj, mul_one, pow_one]
    | succ k _ ih =>
      rw [TensorObj.kronPow, GTCP34Sol.flatteningRank_kron, ih, pow_succ']
  have hle_inf : (2 : ℝ) ^ (n ^ 2 / 4 : ℕ) ≤ MME.tensorAsymptoticRank X := by
    unfold MME.tensorAsymptoticRank
    refine le_ciInf fun M => ?_
    have hM_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
    have hrank_ge : ((2 : ℝ) ^ (n ^ 2 / 4 : ℕ)) ^ (M + 1) ≤
        (tensorRankObj (X.kronPow (M + 1)) : ℝ) := by
      have hnat : (2 ^ (n ^ 2 / 4)) ^ (M + 1) ≤ tensorRankObj (X.kronPow (M + 1)) := by
        calc (2 ^ (n ^ 2 / 4)) ^ (M + 1)
            ≤ (flatteningRank σ₀ X) ^ (M + 1) := Nat.pow_le_pow_left hflat_ge (M + 1)
          _ = flatteningRank σ₀ (X.kronPow (M + 1)) := (hflat_pow (M + 1) (by omega)).symm
          _ ≤ tensorRankObj (X.kronPow (M + 1)) :=
              GTCP34Sol.tensorRankObj_ge_flatteningRank σ₀ (X.kronPow (M + 1))
      have hR : ((2 ^ (n ^ 2 / 4) : ℕ) : ℝ) ^ (M + 1) ≤
          (tensorRankObj (X.kronPow (M + 1)) : ℝ) := by exact_mod_cast hnat
      simpa using hR
    have hrpow := Real.rpow_le_rpow (by positivity) hrank_ge
      (by positivity : (0 : ℝ) ≤ 1 / ((M + 1 : ℕ) : ℝ))
    have hlhs : ((((2 : ℝ) ^ (n ^ 2 / 4 : ℕ)) ^ (M + 1)) ^ (1 / ((M + 1 : ℕ) : ℝ))) =
        (2 : ℝ) ^ (n ^ 2 / 4 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (n ^ 2 / 4 : ℕ)) (M + 1),
        ← Real.rpow_mul (by positivity)]
      have hmul : ((M + 1 : ℕ) : ℝ) * (1 / ((M + 1 : ℕ) : ℝ)) = 1 :=
        mul_one_div_cancel hM_pos.ne'
      rw [hmul, Real.rpow_one]
    rw [hlhs] at hrpow
    simpa [Nat.cast_add, Nat.cast_one] using hrpow
  refine ⟨hle_inf, ?_⟩
  have haR_pos : 0 < MME.tensorAsymptoticRank X :=
    lt_of_lt_of_le (by positivity) hle_inf
  rw [Real.le_logb_iff_rpow_le (by norm_num) haR_pos, Real.rpow_natCast]
  exact hle_inf

/-! ### 3. Upper Bound via Kronecker Decomposition of `wt K (graphDim ⊤ 2)` -/

private def partialQ {n : ℕ} (P : List (Fin n × Fin n)) : Matrix (Fin n) (Fin n) ℕ :=
  fun a b => if (a, b) ∈ P ∨ (b, a) ∈ P then 2 else 1

private noncomputable def edgeKron (K : Type u) [Field K] {n : ℕ} :
    List (Fin n × Fin n) → TensorObj K n
  | [] => TensorObj.oneObj
  | (i, j) :: rest => TensorObj.kron (edgeTensor K i j 2) (edgeKron K rest)

private lemma toQ_edgeKron {K : Type u} [Field K] {n : ℕ} (P : List (Fin n × Fin n)) :
    TensorQ.toQ (edgeKron K P) =
      (P.map fun p => TensorQ.toQ (edgeTensor K p.1 p.2 2)).prod := by
  induction P with
  | nil => rfl
  | cons p rest ih =>
    dsimp [edgeKron]
    rw [TensorQ.toQ_kron, ih, List.map_cons, List.prod_cons]

private lemma kron_restrict_right {K : Type u} [Field K] {d : ℕ}
    (A : TensorObj K d) {B C : TensorObj K d} (hBC : TensorObj.Restrict B C) :
    TensorObj.Restrict (A.kron B) (A.kron C) := by
  obtain ⟨g, hg⟩ := hBC
  refine ⟨fun i => TensorProduct.map LinearMap.id (g i), ?_⟩
  show PiTensorProduct.map (fun i => TensorProduct.map LinearMap.id (g i))
      (interchange A.t C.t) = interchange A.t B.t
  have hcomm1 : ∀ (v : ∀ i, A.V i) (t2 : PiTensorProduct K C.V),
      PiTensorProduct.map (fun i => TensorProduct.map LinearMap.id (g i))
          (interchange (tprod K v) t2) =
        interchange (tprod K v) (PiTensorProduct.map g t2) := by
    intro v t2
    induction t2 using PiTensorProduct.induction_on with
    | smul_tprod r' w =>
      simp only [map_smul, GTCP4Base.interchange_tprod', PiTensorProduct.map_tprod,
        TensorProduct.map_tmul, LinearMap.id_apply]
    | add x y ihx ihy =>
      simp only [map_add, ihx, ihy]
  have hcomm : ∀ (t1 : PiTensorProduct K A.V) (t2 : PiTensorProduct K C.V),
      PiTensorProduct.map (fun i => TensorProduct.map LinearMap.id (g i)) (interchange t1 t2) =
        interchange t1 (PiTensorProduct.map g t2) := by
    intro t1 t2
    induction t1 using PiTensorProduct.induction_on with
    | smul_tprod r v =>
      simp only [map_smul, LinearMap.smul_apply, hcomm1]
    | add x y ihx ihy =>
      simp only [map_add, LinearMap.add_apply, ihx, ihy]
  rw [hcomm, hg]

private lemma partialQ_comb_dim {n : ℕ} (i j : Fin n) (rest : List (Fin n × Fin n))
    (v b : Fin n) (h : (v = i ∧ b = j) ∨ (v = j ∧ b = i)) :
    edgeDim i j 2 v b = partialQ ((i, j) :: rest) v b := by
  dsimp [edgeDim, partialQ]
  rw [if_pos h, if_pos (by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)]

private lemma partialQ_comb_dim' {n : ℕ} (i j : Fin n) (rest : List (Fin n × Fin n))
    (v b : Fin n) (h : ¬ ((v = i ∧ b = j) ∨ (v = j ∧ b = i))) :
    partialQ rest v b = partialQ ((i, j) :: rest) v b := by
  dsimp [partialQ]
  have hiff : ((v, b) ∈ (i, j) :: rest ∨ (b, v) ∈ (i, j) :: rest) ↔
      ((v, b) ∈ rest ∨ (b, v) ∈ rest) := by
    simp only [List.mem_cons, Prod.mk.injEq]
    tauto
  rw [if_congr hiff rfl rfl]

private def partialQCombFn {n : ℕ} (i j : Fin n) (rest : List (Fin n × Fin n)) (v : Fin n)
    (fe : (b : Fin n) → Fin (edgeDim i j 2 v b))
    (fr : (b : Fin n) → Fin (partialQ rest v b)) (b : Fin n) :
    Fin (partialQ ((i, j) :: rest) v b) :=
  if h : (v = i ∧ b = j) ∨ (v = j ∧ b = i) then
    Fin.cast (partialQ_comb_dim i j rest v b h) (fe b)
  else
    Fin.cast (partialQ_comb_dim' i j rest v b h) (fr b)

private def partialQSplitE {n : ℕ} (i j : Fin n) (rest : List (Fin n × Fin n)) (v : Fin n)
    (p' : (b : Fin n) → Fin (partialQ ((i, j) :: rest) v b)) (b : Fin n) :
    Fin (edgeDim i j 2 v b) :=
  if h : (v = i ∧ b = j) ∨ (v = j ∧ b = i) then
    Fin.cast (partialQ_comb_dim i j rest v b h).symm (p' b)
  else ⟨0, by dsimp [edgeDim]; rw [if_neg h]; omega⟩

private def partialQSplitR {n : ℕ} (i j : Fin n) (rest : List (Fin n × Fin n)) (v : Fin n)
    (p' : (b : Fin n) → Fin (partialQ ((i, j) :: rest) v b)) (b : Fin n) :
    Fin (partialQ rest v b) :=
  if h : (v = i ∧ b = j) ∨ (v = j ∧ b = i) then
    ⟨0, by dsimp [partialQ]; split_ifs <;> omega⟩
  else Fin.cast (partialQ_comb_dim' i j rest v b h).symm (p' b)

private lemma partialQSplit_iff {n : ℕ} (i j : Fin n) (hij : i < j) (rest : List (Fin n × Fin n))
    (hrest_lt : ∀ p ∈ rest, p.1 < p.2) (hnot : (i, j) ∉ rest) (v : Fin n)
    (fe : (b : Fin n) → Fin (edgeDim i j 2 v b))
    (fr : (b : Fin n) → Fin (partialQ rest v b))
    (p' : (b : Fin n) → Fin (partialQ ((i, j) :: rest) v b)) :
    (partialQSplitE i j rest v p' = fe ∧ partialQSplitR i j rest v p' = fr) ↔
      p' = partialQCombFn i j rest v fe fr := by
  have hji_not : (j, i) ∉ rest := fun h => absurd (hrest_lt (j, i) h) (lt_asymm hij)
  constructor
  · rintro ⟨he, hr⟩
    funext b; ext
    dsimp [partialQCombFn]
    by_cases h : (v = i ∧ b = j) ∨ (v = j ∧ b = i)
    · rw [dif_pos h]
      have := congrArg Fin.val (congrFun he b)
      dsimp [partialQSplitE] at this; rw [dif_pos h] at this
      simpa using this
    · rw [dif_neg h]
      have := congrArg Fin.val (congrFun hr b)
      dsimp [partialQSplitR] at this; rw [dif_neg h] at this
      simpa using this
  · rintro rfl
    constructor
    · funext b; ext
      dsimp [partialQSplitE, partialQCombFn]
      by_cases h : (v = i ∧ b = j) ∨ (v = j ∧ b = i)
      · rw [dif_pos h, dif_pos h]; rfl
      · rw [dif_neg h]
        have hdim : edgeDim i j 2 v b = 1 := by dsimp [edgeDim]; rw [if_neg h]
        have hlt := (fe b).2
        omega
    · funext b; ext
      dsimp [partialQSplitR, partialQCombFn]
      by_cases h : (v = i ∧ b = j) ∨ (v = j ∧ b = i)
      · rw [dif_pos h]
        have hdim : partialQ rest v b = 1 := by
          dsimp [partialQ]
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [if_neg (by tauto)]
          · rw [if_neg (by tauto)]
        have hlt := (fr b).2
        omega
      · rw [dif_neg h, dif_neg h]; rfl

private noncomputable def partialQCombMap (K : Type u) [Field K] {n : ℕ}
    (i j : Fin n) (rest : List (Fin n × Fin n)) (v : Fin n) :
    ((edgeTensor K i j 2).V v ⊗[K] (wt K (partialQ rest)).V v) →ₗ[K]
      (wt K (partialQ ((i, j) :: rest))).V v :=
  TensorProduct.lift
    { toFun := fun (g₁ : (edgeTensor K i j 2).V v) =>
        { toFun := fun (g₂ : (wt K (partialQ rest)).V v) =>
            (fun p' => (g₁ : ((b : Fin n) → Fin (edgeDim i j 2 v b)) → K)
                (partialQSplitE i j rest v p') *
              (g₂ : ((b : Fin n) → Fin (partialQ rest v b)) → K)
                (partialQSplitR i j rest v p') :
              (wt K (partialQ ((i, j) :: rest))).V v)
          map_add' := fun x y => by
            funext p'
            change g₁ (partialQSplitE i j rest v p') *
                (x (partialQSplitR i j rest v p') + y (partialQSplitR i j rest v p')) =
              g₁ (partialQSplitE i j rest v p') * x (partialQSplitR i j rest v p') +
                g₁ (partialQSplitE i j rest v p') * y (partialQSplitR i j rest v p')
            ring
          map_smul' := fun r x => by
            funext p'
            change g₁ (partialQSplitE i j rest v p') * (r * x (partialQSplitR i j rest v p')) =
              r * (g₁ (partialQSplitE i j rest v p') * x (partialQSplitR i j rest v p'))
            ring }
      map_add' := fun x y => by
        ext g₂; funext p'
        change (x (partialQSplitE i j rest v p') + y (partialQSplitE i j rest v p')) *
            g₂ (partialQSplitR i j rest v p') =
          x (partialQSplitE i j rest v p') * g₂ (partialQSplitR i j rest v p') +
            y (partialQSplitE i j rest v p') * g₂ (partialQSplitR i j rest v p')
        ring
      map_smul' := fun r x => by
        ext g₂; funext p'
        change (r * x (partialQSplitE i j rest v p')) * g₂ (partialQSplitR i j rest v p') =
          r * (x (partialQSplitE i j rest v p') * g₂ (partialQSplitR i j rest v p'))
        ring }

private noncomputable def wtBasisVec {K : Type u} [Field K] {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℕ) (v : Fin n) (x : (j : Fin n) → Fin (Q v j)) :
    (wt K Q).V v :=
  Pi.single x (1 : K)

private lemma partialQCombMap_single (K : Type u) [Field K] {n : ℕ}
    (i j : Fin n) (hij : i < j) (rest : List (Fin n × Fin n))
    (hrest_lt : ∀ p ∈ rest, p.1 < p.2) (hnot : (i, j) ∉ rest) (v : Fin n)
    (fe : (b : Fin n) → Fin (edgeDim i j 2 v b))
    (fr : (b : Fin n) → Fin (partialQ rest v b)) :
    partialQCombMap K i j rest v
        (wtBasisVec (edgeDim i j 2) v fe ⊗ₜ[K] wtBasisVec (partialQ rest) v fr) =
      wtBasisVec (partialQ ((i, j) :: rest)) v (partialQCombFn i j rest v fe fr) := by
  funext p'
  change (Pi.single fe (1 : K) : ((b : Fin n) → Fin (edgeDim i j 2 v b)) → K)
        (partialQSplitE i j rest v p') *
      (Pi.single fr (1 : K) : ((b : Fin n) → Fin (partialQ rest v b)) → K)
        (partialQSplitR i j rest v p') =
    (Pi.single (partialQCombFn i j rest v fe fr) (1 : K) :
      ((b : Fin n) → Fin (partialQ ((i, j) :: rest) v b)) → K) p'
  by_cases hp : p' = partialQCombFn i j rest v fe fr
  · subst hp
    have hpair := (partialQSplit_iff i j hij rest hrest_lt hnot v fe fr _).mpr rfl
    rw [hpair.1, hpair.2, Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_same, mul_one]
  · have hne : ¬ (partialQSplitE i j rest v p' = fe ∧ partialQSplitR i j rest v p' = fr) :=
      fun h => hp ((partialQSplit_iff i j hij rest hrest_lt hnot v fe fr p').mp h)
    rw [Pi.single_eq_of_ne hp]
    by_cases he : partialQSplitE i j rest v p' = fe
    · have hr : partialQSplitR i j rest v p' ≠ fr := fun h => hne ⟨he, h⟩
      rw [Pi.single_eq_of_ne hr, mul_zero]
    · rw [Pi.single_eq_of_ne he, zero_mul]

open scoped Classical in
private lemma wt_partialQ_cons_restrict {K : Type u} [Field K] {n : ℕ}
    (i j : Fin n) (hij : i < j) (rest : List (Fin n × Fin n))
    (hrest_lt : ∀ p ∈ rest, p.1 < p.2) (hnot : (i, j) ∉ rest) :
    TensorObj.Restrict (wt K (partialQ ((i, j) :: rest)))
      (TensorObj.kron (edgeTensor K i j 2) (wt K (partialQ rest))) := by
  have hQr_pos : ∀ a b : Fin n, 0 < partialQ rest a b := fun a b => by
    dsimp [partialQ]; split_ifs <;> omega
  have hji_not : (j, i) ∉ rest := fun h => absurd (hrest_lt (j, i) h) (lt_asymm hij)
  refine ⟨partialQCombMap K i j rest, ?_⟩
  change PiTensorProduct.map (partialQCombMap K i j rest)
      (interchange (edgeTensor K i j 2).t (wt K (partialQ rest)).t) =
      (wt K (partialQ ((i, j) :: rest))).t
  rw [GTCP4Base.edgeTensor_t_eq' i j hij.ne]
  let SymmR := Finset.univ.filter
    (fun lab : (a : Fin n) → (b : Fin n) → Fin (partialQ rest a b) => IsSymmLabel lab)
  let Symm' := Finset.univ.filter
    (fun lab : (a : Fin n) → (b : Fin n) → Fin (partialQ ((i, j) :: rest) a b) => IsSymmLabel lab)
  have hwtR : (wt K (partialQ rest)).t =
      ∑ lab ∈ SymmR, tprod K (fun v => wtBasisVec (K := K) (partialQ rest) v (lab v)) := rfl
  have hwt' : (wt K (partialQ ((i, j) :: rest))).t =
      ∑ lab' ∈ Symm', tprod K (fun v => wtBasisVec (K := K) (partialQ ((i, j) :: rest)) v (lab' v)) := rfl
  rw [hwtR, hwt']
  have hsum_inter :
      interchange (∑ c : Fin 2, tprod K (GTCP4Base.eEdge' (K := K) i j c))
          (∑ lab ∈ SymmR, tprod K (fun v => wtBasisVec (K := K) (partialQ rest) v (lab v))) =
        ∑ p ∈ (Finset.univ : Finset (Fin 2)) ×ˢ SymmR,
          interchange (tprod K (GTCP4Base.eEdge' (K := K) i j p.1))
            (tprod K (fun v => wtBasisVec (K := K) (partialQ rest) v (p.2 v))) := by
    conv_lhs => arg 1; rw [map_sum]
    rw [LinearMap.sum_apply]
    simp_rw [map_sum]
    exact (Finset.sum_product' _ _ _).symm
  rw [hsum_inter, map_sum]
  let pairToLab : Fin 2 × ((a : Fin n) → (b : Fin n) → Fin (partialQ rest a b)) →
      (a : Fin n) → (b : Fin n) → Fin (partialQ ((i, j) :: rest) a b) := fun ⟨c, lab⟩ a =>
    partialQCombFn i j rest a (GTCP4Base.edgeLab' i j c a) (lab a)
  have hterm_eq : ∀ p : Fin 2 × ((a : Fin n) → (b : Fin n) → Fin (partialQ rest a b)),
      PiTensorProduct.map (partialQCombMap K i j rest)
          (interchange (tprod K (GTCP4Base.eEdge' (K := K) i j p.1))
            (tprod K (fun v => wtBasisVec (K := K) (partialQ rest) v (p.2 v)))) =
        tprod K (fun v => wtBasisVec (K := K) (partialQ ((i, j) :: rest)) v (pairToLab p v)) := fun p => by
    rw [GTCP4Base.interchange_tprod', PiTensorProduct.map_tprod]
    congr 1; funext v
    exact partialQCombMap_single K i j hij rest hrest_lt hnot v
      (GTCP4Base.edgeLab' i j p.1 v) (p.2 v)
  refine Finset.sum_bij (fun p _ => pairToLab p) ?_ ?_ ?_ fun p _ => hterm_eq p
  · rintro ⟨c, lab⟩ hp
    have hlab : IsSymmLabel lab := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b => ?_⟩
    dsimp [pairToLab, partialQCombFn]
    by_cases h1 : (a = i ∧ b = j) ∨ (a = j ∧ b = i)
    · have h2 : (b = i ∧ a = j) ∨ (b = j ∧ a = i) := by tauto
      rw [dif_pos h1, dif_pos h2]
      rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · simp only [Fin.val_cast]; rw [ha, hb]; dsimp [GTCP4Base.edgeLab']
        rw [dif_pos ⟨rfl, rfl⟩, dif_neg (fun h => hij.ne h.1.symm), dif_pos ⟨rfl, rfl⟩]; simp
      · simp only [Fin.val_cast]; rw [ha, hb]; dsimp [GTCP4Base.edgeLab']
        rw [dif_neg (fun h => hij.ne h.1.symm), dif_pos ⟨rfl, rfl⟩, dif_pos ⟨rfl, rfl⟩]; simp
    · have h2 : ¬ ((b = i ∧ a = j) ∨ (b = j ∧ a = i)) := by tauto
      rw [dif_neg h1, dif_neg h2]
      simpa using hlab a b
  · rintro ⟨c1, lab1⟩ hp1 ⟨c2, lab2⟩ hp2 heq
    have hc : c1 = c2 := by
      have hv := congrArg Fin.val (congrFun (congrFun heq i) j)
      dsimp [pairToLab, partialQCombFn] at hv
      rw [dif_pos (.inl ⟨rfl, rfl⟩), dif_pos (.inl ⟨rfl, rfl⟩)] at hv
      dsimp [GTCP4Base.edgeLab'] at hv
      rw [dif_pos ⟨rfl, rfl⟩, dif_pos ⟨rfl, rfl⟩] at hv
      exact Fin.ext hv
    have hl : lab1 = lab2 := by
      funext a b; ext
      by_cases h1 : (a = i ∧ b = j) ∨ (a = j ∧ b = i)
      · rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [ha, hb]
          have hQr_ij : partialQ rest i j = 1 := by dsimp [partialQ]; rw [if_neg (by tauto)]
          have ha' := (lab1 i j).2; have hb' := (lab2 i j).2; omega
        · rw [ha, hb]
          have hQr_ji : partialQ rest j i = 1 := by dsimp [partialQ]; rw [if_neg (by tauto)]
          have ha' := (lab1 j i).2; have hb' := (lab2 j i).2; omega
      · have hv := congrArg Fin.val (congrFun (congrFun heq a) b)
        dsimp [pairToLab, partialQCombFn] at hv
        rw [dif_neg h1, dif_neg h1] at hv
        simpa using hv
    cases hc; cases hl; rfl
  · intro lab' hlab'
    have hsymm' : IsSymmLabel lab' := (Finset.mem_filter.mp hlab').2
    let c : Fin 2 := Fin.cast (by dsimp [partialQ]; simp : partialQ ((i, j) :: rest) i j = 2)
      (lab' i j)
    let lab : (a : Fin n) → (b : Fin n) → Fin (partialQ rest a b) := fun a b =>
      if h : (a = i ∧ b = j) ∨ (a = j ∧ b = i) then ⟨0, hQr_pos a b⟩
      else Fin.cast (partialQ_comb_dim' i j rest a b h).symm (lab' a b)
    refine ⟨(c, lab), Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b => ?_⟩⟩, ?_⟩
    · dsimp [lab]
      by_cases h1 : (a = i ∧ b = j) ∨ (a = j ∧ b = i)
      · have h2 : (b = i ∧ a = j) ∨ (b = j ∧ a = i) := by tauto
        rw [dif_pos h1, dif_pos h2]
      · have h2 : ¬ ((b = i ∧ a = j) ∨ (b = j ∧ a = i)) := by tauto
        rw [dif_neg h1, dif_neg h2]
        simpa using hsymm' a b
    · funext a b; ext
      dsimp [pairToLab, partialQCombFn]
      by_cases h1 : (a = i ∧ b = j) ∨ (a = j ∧ b = i)
      · rw [dif_pos h1]
        rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · simp only [Fin.val_cast]; rw [ha, hb]; dsimp [GTCP4Base.edgeLab', c]; rw [dif_pos ⟨rfl, rfl⟩]; rfl
        · simp only [Fin.val_cast]; rw [ha, hb]; dsimp [GTCP4Base.edgeLab', c]
          rw [dif_neg (fun h => hij.ne h.1.symm), dif_pos ⟨rfl, rfl⟩]
          simp only [Fin.val_cast]; exact hsymm' i j
      · rw [dif_neg h1]; dsimp [lab]; rw [dif_neg h1]; rfl

open scoped Classical in
private lemma wt_partialQ_restrict_edgeKron {K : Type u} [Field K] {n : ℕ}
    (P : List (Fin n × Fin n)) (hnd : P.Nodup) (hlt : ∀ p ∈ P, p.1 < p.2) :
    TensorObj.Restrict (wt K (partialQ P)) (edgeKron K P) := by
  induction P with
  | nil =>
    dsimp [edgeKron]
    let lab0 : (a : Fin n) → (b : Fin n) → Fin (partialQ ([] : List (Fin n × Fin n)) a b) :=
      fun _ _ => ⟨0, Nat.one_pos⟩
    let f_nil : ∀ v : Fin n,
        K →ₗ[K] (((b : Fin n) → Fin (partialQ ([] : List (Fin n × Fin n)) v b)) → K) :=
      fun v =>
        { toFun := fun (c : K) => c • (Pi.single (lab0 v) (1 : K) :
            ((b : Fin n) → Fin (partialQ ([] : List (Fin n × Fin n)) v b)) → K)
          map_add' := fun x y => add_smul x y _
          map_smul' := fun r x => smul_assoc r x _ }
    have ht : PiTensorProduct.map f_nil (tprod K (fun _ : Fin n => (1 : K))) =
        (wt K (partialQ ([] : List (Fin n × Fin n)))).t := by
      rw [PiTensorProduct.map_tprod]
      have hfilt : Finset.univ.filter
          (fun lab : (a : Fin n) → (b : Fin n) → Fin (partialQ ([] : List (Fin n × Fin n)) a b) =>
            IsSymmLabel lab) = {lab0} := by
        ext lab
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _; funext a b; ext
          have h1 : partialQ ([] : List (Fin n × Fin n)) a b = 1 := rfl
          have h2 := (lab a b).2
          omega
        · rintro rfl a b; rfl
      change tprod K (fun v => (1 : K) • (Pi.single (lab0 v) (1 : K) :
          ((b : Fin n) → Fin (partialQ ([] : List (Fin n × Fin n)) v b)) → K)) =
        ∑ lab ∈ Finset.univ.filter
          (fun lab : (a : Fin n) → (b : Fin n) → Fin (partialQ ([] : List (Fin n × Fin n)) a b) =>
            IsSymmLabel lab),
          tprod K (fun v => (Pi.single (lab v) (1 : K) :
            ((b : Fin n) → Fin (partialQ ([] : List (Fin n × Fin n)) v b)) → K))
      rw [hfilt, Finset.sum_singleton]
      congr 1; funext v; simp
    exact ⟨f_nil, ht⟩
  | cons p rest ih =>
    rcases p with ⟨i, j⟩
    rw [List.nodup_cons] at hnd
    have hij : i < j := hlt (i, j) List.mem_cons_self
    have hrest_lt : ∀ q ∈ rest, q.1 < q.2 := fun q hq => hlt q (List.mem_cons_of_mem _ hq)
    have h1 : TensorObj.Restrict (wt K (partialQ ((i, j) :: rest)))
        (TensorObj.kron (edgeTensor K i j 2) (wt K (partialQ rest))) :=
      wt_partialQ_cons_restrict i j hij rest hrest_lt hnd.1
    have h2 : TensorObj.Restrict (TensorObj.kron (edgeTensor K i j 2) (wt K (partialQ rest)))
        (edgeKron K ((i, j) :: rest)) :=
      kron_restrict_right (edgeTensor K i j 2) (ih hnd.2 hrest_lt)
    exact TensorObj.Restrict.trans h1 h2

private lemma wt_completeGraph_upper_bound {K : Type u} [Field K] {n : ℕ} (hn : 2 ≤ n) :
    Real.logb 2 (MME.tensorAsymptoticRank (wt K (graphDim (⊤ : SimpleGraph (Fin n)) 2))) ≤
      (n : ℝ) ^ 2 / 4 := by
  have hn1 : 1 < n := by omega
  set X := wt K (graphDim (⊤ : SimpleGraph (Fin n)) 2)
  have hX_lo : (2 : ℝ) ^ (n ^ 2 / 4 : ℕ) ≤ MME.tensorAsymptoticRank X :=
    (wt_completeGraph_lower_bound (K := K) hn).1
  have hX_pos : 0 < MME.tensorAsymptoticRank X := lt_of_lt_of_le (by positivity) hX_lo
  rw [Real.logb_le_iff_le_rpow (by norm_num) hX_pos]
  rw [MME.TensorQ.tensorAsymptoticRank_eq hn1 X, MME.mme_strassen_duality]
  have : Nonempty (Spec K n hn1) :=
    MME.mme_spectrum_nonempty (MME.TensorQ.tensorStrassen K n hn1)
  refine ciSup_le fun φ => ?_
  let upperPairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
  let P : List (Fin n × Fin n) := upperPairs.toList
  have hPQ : partialQ P = graphDim (⊤ : SimpleGraph (Fin n)) 2 := by
    funext a b
    dsimp [partialQ, graphDim, P, upperPairs]
    simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.top_adj]
    by_cases hab : a = b
    · subst hab; simp
    · rw [if_pos (lt_or_gt_of_ne hab), if_pos hab]
  have hrest : TensorObj.Restrict X (edgeKron K P) := by
    change TensorObj.Restrict (wt K (graphDim (⊤ : SimpleGraph (Fin n)) 2)) (edgeKron K P)
    rw [← hPQ]
    exact wt_partialQ_restrict_edgeKron P (Finset.nodup_toList upperPairs)
      fun p hp => (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2
  have hleQ : (TensorQ.tensorStrassen K n hn1).le (TensorQ.toQ X) (TensorQ.toQ (edgeKron K P)) :=
    (TensorQ.le_toQ X (edgeKron K P)).mpr hrest
  have hφ_le : φ (TensorQ.toQ X) ≤ φ (TensorQ.toQ (edgeKron K P)) := φ.monotone' hleQ
  have hprod_eq : φ (TensorQ.toQ (edgeKron K P)) =
      ∏ p ∈ upperPairs, φ (TensorQ.toQ (edgeTensor K p.1 p.2 2)) := by
    rw [toQ_edgeKron, map_list_prod, List.map_map]
    have hms : (P.map (fun p => φ (TensorQ.toQ (edgeTensor K p.1 p.2 2)))).prod =
        (upperPairs.val.map (fun p => φ (TensorQ.toQ (edgeTensor K p.1 p.2 2)))).prod := by
      rw [← Multiset.prod_coe (P.map (fun p => φ (TensorQ.toQ (edgeTensor K p.1 p.2 2)))),
        ← Multiset.map_coe]
      congr 1
      exact Multiset.map_congr (Finset.coe_toList upperPairs) fun _ _ => rfl
    exact hms
  rw [hprod_eq] at hφ_le
  rcases eq_or_lt_of_le hn with rfl | hn3
  · have hup2 : upperPairs = {(0, 1)} := by decide
    rw [hup2, Finset.prod_singleton] at hφ_le
    have hed : (TensorQ.tensorStrassen K 2 hn1).le
        (TensorQ.toQ (edgeTensor K (0 : Fin 2) 1 2)) ((2 : ℕ) : TensorQ K 2) := by
      show TensorQ.le (TensorQ.toQ (edgeTensor K (0 : Fin 2) 1 2)) ((2 : ℕ) : TensorQ K 2)
      rw [TensorQ.natCast_eq, TensorQ.le_toQ]
      exact GTCP4Base.edgeTensor_le_diagObj (0 : Fin 2) 1 (by decide)
    have hφ2 := φ.monotone' hed
    change φ (TensorQ.toQ (edgeTensor K (0 : Fin 2) 1 2)) ≤ φ ((2 : ℕ) : TensorQ K 2) at hφ2
    rw [map_natCast] at hφ2
    calc φ (TensorQ.toQ X) ≤ φ (TensorQ.toQ (edgeTensor K (0 : Fin 2) 1 2)) := hφ_le
      _ ≤ ((2 : ℕ) : ℝ) := hφ2
      _ = (2 : ℝ) ^ ((2 : ℝ) ^ 2 / 4) := by norm_num
  · have hterm_pow : ∀ p ∈ upperPairs,
        φ (TensorQ.toQ (edgeTensor K p.1 p.2 2)) = (2 : ℝ) ^ specWeight φ p.1 p.2 :=
      fun p hp => GTCP4Base.spec_edgeTensor_pow hn1 φ
        (Finset.mem_filter.mp hp).2.ne (by norm_num)
    have hprod_pow : (∏ p ∈ upperPairs, φ (TensorQ.toQ (edgeTensor K p.1 p.2 2))) =
        (2 : ℝ) ^ (∑ p ∈ upperPairs, specWeight φ p.1 p.2) := by
      rw [Finset.prod_congr rfl hterm_pow, Real.rpow_sum_of_pos zero_lt_two]
    rw [hprod_pow] at hφ_le
    have hsum_eq : ∑ p ∈ upperPairs, specWeight φ p.1 p.2 =
        (Nat.choose n 2 : ℝ) * tPhi φ := by
      have hm_ne : (Nat.choose n 2 : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : 2 ≤ n)).ne'
      dsimp [tPhi, upperPairs]
      rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
      field_simp [hm_ne]
    obtain ⟨hpos_p, hsym_p, hnorm_p, hup_p⟩ := GTCP4Base.lem_profile_basic hn1 hn3 φ
    set t_φ := tPhi φ
    have ht_pos : 0 < t_φ := GTCP4Base.tPhi_pos hn1 hn3 φ
    let F_prof : (Fin (n - 1) → ℕ) → ℝ := fun a =>
      if ∀ j, 0 < a j then profile φ a else 1
    have hF_pos : ∀ a, (∀ j, 0 < a j) → 0 < F_prof a := fun a ha => by
      dsimp [F_prof]; rw [if_pos ha]; exact hpos_p a ha
    have hF_sym : ∀ (a : Fin (n - 1) → ℕ) (σ : Equiv.Perm (Fin (n - 1))),
        (∀ j, 0 < a j) → F_prof (a ∘ σ) = F_prof a := fun a σ ha => by
      dsimp [F_prof]; rw [if_pos (fun j => ha (σ j)), if_pos ha]; exact hsym_p σ a ha
    have hF_one : F_prof (fun _ => 1) = 1 := by
      dsimp [F_prof]; rw [if_pos (fun _ => Nat.one_pos)]
      have h1 := hnorm_p 1 Nat.one_pos
      simpa using h1
    have hF_conc : ∀ (a : Fin (n - 1) → ℕ) (j : Fin (n - 1)),
        (∀ k, 0 < a k) → 2 ≤ a j →
        F_prof (Function.update a j (a j + 1)) + F_prof (Function.update a j (a j - 1)) ≤
          2 * F_prof a := fun a j ha haj => by
      have ha1 : ∀ k, 0 < Function.update a j (a j + 1) k := fun k => by
        by_cases hk : k = j
        · subst hk; rw [Function.update_self]; omega
        · rw [Function.update_of_ne hk]; exact ha k
      have ha2 : ∀ k, 0 < Function.update a j (a j - 1) k := fun k => by
        by_cases hk : k = j
        · subst hk; rw [Function.update_self]; omega
        · rw [Function.update_of_ne hk]; exact ha k
      dsimp [F_prof]; rw [if_pos ha1, if_pos ha2, if_pos ha]
      simpa only [Function.update_eq_self] using GTCP45.lem_concavity hn1 hn3 φ j a ha (a j) haj
    have hF_trip : ∀ (a : Fin (n - 1) → ℕ) (j : Fin (n - 1)),
        (∀ k, 0 < a k) →
        3 * F_prof a ≤
          F_prof (Function.update a j (3 * a j + ∑ k ∈ Finset.univ.erase j, (a k - 1))) :=
      fun a j ha => by
        have ha3 : ∀ k, 0 < Function.update a j
            (3 * a j + ∑ k' ∈ Finset.univ.erase j, (a k' - 1)) k := fun k => by
          by_cases hk : k = j
          · subst hk; rw [Function.update_self]; have := ha k; omega
          · rw [Function.update_of_ne hk]; exact ha k
        dsimp [F_prof]; rw [if_pos ha, if_pos ha3]
        simpa only [Function.update_eq_self] using GTCP48.lem_tripling hn1 hn3 φ j a ha (a j) (ha j)
    have hgrowth_a : ∀ a : ℕ, 2 ≤ a →
        2 * ((n - 1 : ℕ) : ℝ) / (n : ℝ) ≤
          (1 / t_φ) * (1 + Real.log ((n - 1 : ℕ) : ℝ) / Real.log (a : ℝ)) := by
      intro a ha2
      have ha_pos : 0 < a := by omega
      have hg := lem_diagonal_growth hn3 F_prof hF_pos hF_sym hF_one hF_conc hF_trip ha_pos
      dsimp [F_prof] at hg
      rw [if_pos (fun _ => ha_pos)] at hg
      have hu := hup_p (fun _ => a) (fun _ => ha_pos)
      have hout_le : ((1 + ∑ _j : Fin (n - 1), (a - 1) : ℕ) : ℝ) ≤
          ((n - 1 : ℕ) : ℝ) * (a : ℝ) := by
        have hnat : 1 + ∑ _j : Fin (n - 1), (a - 1) ≤ (n - 1) * a := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          have : (n - 1) * a = (n - 1) * (a - 1) + (n - 1) := by
            conv_lhs => rw [show a = (a - 1) + 1 by omega]
            rw [mul_add, mul_one]
          omega
        exact_mod_cast hnat
      have hsand : (a : ℝ) ^ (2 * ((n - 1 : ℕ) : ℝ) / (n : ℝ)) ≤
          (((n - 1 : ℕ) : ℝ) * (a : ℝ)) ^ (1 / t_φ) :=
        hg.trans (hu.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hout_le (by positivity)))
      have haR_gt1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast ha2
      have hloga_pos : 0 < Real.log (a : ℝ) := Real.log_pos haR_gt1
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) hsand
      rw [Real.log_rpow (by linarith), Real.log_rpow (mul_pos hn1_pos (by linarith)),
        Real.log_mul hn1_pos.ne' (by linarith)] at hlog
      have hdiv := (div_le_div_iff_of_pos_right hloga_pos).mpr hlog
      have hrhs : (1 / t_φ * (Real.log ((n - 1 : ℕ) : ℝ) + Real.log (a : ℝ))) / Real.log (a : ℝ) =
          (1 / t_φ) * (1 + Real.log ((n - 1 : ℕ) : ℝ) / Real.log (a : ℝ)) := by
        field_simp [hloga_pos.ne']
        ring
      rw [mul_div_cancel_right₀ _ hloga_pos.ne', hrhs] at hdiv
      exact hdiv
    have hlim_le : 2 * ((n - 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 / t_φ := by
      have htend : Filter.Tendsto
          (fun m : ℕ => (1 / t_φ) *
            (1 + Real.log ((n - 1 : ℕ) : ℝ) / Real.log (((2 ^ (m + 1) : ℕ) : ℝ))))
          Filter.atTop (nhds ((1 / t_φ) * (1 + 0))) := by
        refine Filter.Tendsto.const_mul _ (tendsto_const_nhds.add ?_)
        have hlog_pow : ∀ m : ℕ, Real.log (((2 ^ (m + 1) : ℕ) : ℝ)) =
            ((m + 1 : ℕ) : ℝ) * Real.log 2 := fun m => by
          rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
        simp_rw [hlog_pow, div_mul_eq_div_div]
        have h1 : Filter.Tendsto
            (fun m : ℕ => (Real.log ((n - 1 : ℕ) : ℝ) / Real.log 2) * (((m + 1 : ℕ) : ℝ))⁻¹)
            Filter.atTop (nhds ((Real.log ((n - 1 : ℕ) : ℝ) / Real.log 2) * 0)) :=
          tendsto_const_nhds.mul
            ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1))
        simp only [mul_zero] at h1
        refine h1.congr fun m => ?_
        ring
      simp only [add_zero, mul_one] at htend
      exact ge_of_tendsto htend <| Filter.Eventually.of_forall fun m =>
        hgrowth_a (2 ^ (m + 1)) (by
          have : 2 ^ 1 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right zero_lt_two (by omega)
          simpa using this)
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [div_le_div_iff₀ hn_pos ht_pos] at hlim_le
    have ht_bound : t_φ ≤ (n : ℝ) / (2 * ((n - 1 : ℕ) : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hch2 : (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) / 2 := by
      have hR : (n.choose 2 : ℝ) * 2 = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast choose_two_mul_two n
      linarith
    have hexp_le : ∑ p ∈ upperPairs, specWeight φ p.1 p.2 ≤ (n : ℝ) ^ 2 / 4 := by
      rw [hsum_eq]
      calc (Nat.choose n 2 : ℝ) * t_φ
          ≤ (Nat.choose n 2 : ℝ) * ((n : ℝ) / (2 * ((n - 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left ht_bound (Nat.cast_nonneg _)
        _ = (n : ℝ) ^ 2 / 4 := by
            rw [hch2]
            have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp [hn1_ne]
            ring
    exact hφ_le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le)

theorem thm_complete_graph {K : Type u} [Field K] {n : ℕ} (hn : 2 ≤ n) :
    ((n ^ 2 / 4 : ℕ) : ℝ) ≤
        Real.logb 2 (MME.tensorAsymptoticRank (wt K (graphDim (⊤ : SimpleGraph (Fin n)) 2))) ∧
      Real.logb 2 (MME.tensorAsymptoticRank (wt K (graphDim (⊤ : SimpleGraph (Fin n)) 2))) ≤
        (n : ℝ) ^ 2 / 4 :=
  ⟨(wt_completeGraph_lower_bound hn).2, wt_completeGraph_upper_bound hn⟩

end GTCP410

theorem solution {K : Type u} [Field K] {n : ℕ} (hn : 2 ≤ n) :
    ((n ^ 2 / 4 : ℕ) : ℝ) ≤
        Real.logb 2 (MME.tensorAsymptoticRank (GraphTensorCP.wt K (GraphTensorCP.graphDim (⊤ : SimpleGraph (Fin n)) 2))) ∧
      Real.logb 2 (MME.tensorAsymptoticRank (GraphTensorCP.wt K (GraphTensorCP.graphDim (⊤ : SimpleGraph (Fin n)) 2))) ≤
        (n : ℝ) ^ 2 / 4 :=
  GTCP410.thm_complete_graph hn
