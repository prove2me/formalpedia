-- Prove2me | solution 1 for GraphTensorCP.Supplement.theorem_3_4
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-18T08:13:31.802571+00:00
-- url     : https://prove2.me/submissions/63bee264-caf0-4f9c-bd08-88e1d22fa175

import Mathlib
import Definitions.hex_2b.hex_a0.Def_mme_tensor
import Definitions.hex_c9.hex_ba.Def_mme_degeneration
import Definitions.hex_30.hex_20.Def_mme_tensor_rank
import Definitions.hex_8f.hex_c5.Def_mme_tensor_quotient
import Definitions.hex_10.hex_e6.Def_mme_rank_bridge
import Definitions.hex_13.hex_e3.Def_mme_duality
import Definitions.hex_95.hex_78.Def_mme_flattening
import Definitions.hex_00.hex_f1.Def_GraphTensorCP_polyMulTensor
import Definitions.hex_e5.hex_3d.Def_GraphTensorCP_specWeight
import Definitions.hex_46.hex_37.Def_GraphTensorCP_IsAlignedPartialSum
import Definitions.hex_8a.hex_f8.Def_GraphTensorCP_wt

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

theorem solution {K : Type u} [Field K] {k M : ℕ} (hk : 2 ≤ k) (hM : 1 ≤ M)
    (A : MME.TensorObj K k) (B : Fin M → MME.TensorObj K k)
    (hAB : GraphTensorCP.IsAlignedPartialSum A B) :
    MME.Degenerates
      (MME.TensorObj.bigAdd fun h : Fin M =>
        MME.TensorObj.kron (B h)
          (GraphTensorCP.edgeTensor K ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩ M))
      (MME.TensorObj.bigAdd fun _ : Fin (1 + (k - 1) * (M - 1)) => A) :=
  GTCP34Sol.theorem_3_4 hk hM A B hAB
