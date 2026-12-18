-- Prove2me | solution 1 for RandQLDPCGV.lemma_4_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:07:43.403061+00:00
-- url     : https://prove2.me/submissions/2bf3fa4e-c1f7-43d8-9800-05d8bc27b268

import Mathlib
import Definitions.hex_80.hex_5d.Def_RandQLDPCGV_Concat

open RandQLDPCGV
namespace L46

variable {p : ℕ}

lemma symp_apply {ι : Type*} [Fintype ι] (v w : QV p ι) :
    symp v w = ∑ i, ((v i).1 * (w i).2 - (v i).2 * (w i).1) := rfl

lemma symp_antisymm {ι : Type*} [Fintype ι] (v w : QV p ι) : symp v w = - symp w v := by
  rw [symp_apply, symp_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma symp_single {ι : Type*} [Fintype ι] [DecidableEq ι] (v : QV p ι) (i : ι)
    (x : ZMod p × ZMod p) : symp v (Pi.single i x) = (v i).1 * x.2 - (v i).2 * x.1 := by
  rw [symp_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_apply, hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

lemma symp_nondeg {ι : Type*} [Fintype ι] :
    (symp : LinearMap.BilinForm (ZMod p) (QV p ι)).Nondegenerate := by
  classical
  have left : ∀ v : QV p ι, (∀ w, symp v w = 0) → v = 0 := by
    intro v hv
    funext i
    have h1 := hv (Pi.single i (0, 1))
    have h2 := hv (Pi.single i (1, 0))
    rw [symp_single] at h1 h2
    simp only [mul_one, mul_zero, sub_zero, zero_sub, neg_eq_zero] at h1 h2
    ext
    · simpa using h1
    · simpa using h2
  refine ⟨left, fun w hw => left w fun v => ?_⟩
  rw [symp_antisymm, hw v, neg_zero]

lemma finrank_QV [Fact p.Prime] {ι : Type*} [Fintype ι] :
    Module.finrank (ZMod p) (QV p ι) = 2 * Fintype.card ι := by
  rw [Module.finrank_pi_fintype]
  simp [Module.finrank_prod]
  ring

lemma finrank_sympPerp [Fact p.Prime] {ι : Type*} [Fintype ι] (L : Submodule (ZMod p) (QV p ι)) :
    Module.finrank (ZMod p) (sympPerp L) = 2 * Fintype.card ι - Module.finrank (ZMod p) L := by
  have := LinearMap.BilinForm.finrank_orthogonal (symp_nondeg (p := p) (ι := ι)) L
  rw [finrank_QV] at this
  exact this

lemma symp_blocks {κ ν : Type*} [Fintype κ] [Fintype ν] (w z : QV p (κ × ν)) :
    symp w z = ∑ i, symp (block w i) (block z i) := by
  rw [symp_apply, Fintype.sum_prod_type]
  rfl

lemma mem_sympPerp {ι : Type*} [Fintype ι] (L : Submodule (ZMod p) (QV p ι)) (v : QV p ι) :
    v ∈ sympPerp L ↔ ∀ u ∈ L, symp u v = 0 := Iff.rfl

end L46

/-- Lemma 4.6 (arXiv:2610.02648v1, p. 20): if the outer code has (`q`-ary) distance at least
`δ_out n` and every inner code `L_i` has (`p`-ary) distance at least `δ_inn n_inn`, then the
concatenated code has distance at least `δ_out δ_inn n n_inn`, for every choice of the encodings. -/
theorem solution {p : ℕ} [Fact p.Prime] {n m ninn : ℕ}
    (Lout : Submodule (ZMod p) (QV p (Fin n × Fin m))) (hLout : IsIsotropic Lout)
    (L : Fin n → Submodule (ZMod p) (QV p (Fin ninn)))
    (φ : Fin n → (QV p (Fin m) →ₗ[ZMod p] QV p (Fin ninn)))
    (hφ : ∀ i, IsInnerEncoding (L i) (φ i))
    (δout δinn : ℝ) (hδout : 0 ≤ δout) (hδinn : 0 ≤ δinn)
    (hout : DistAtLeast wtBlk Lout (δout * n))
    (hinn : ∀ i, DistAtLeast wt (L i) (δinn * ninn)) :
    DistAtLeast wt (concat Lout L φ) (δout * δinn * (n * ninn)) := by
  classical
  intro v hv hvL
  -- every block of `v` is symplectic-orthogonal to the inner code
  have hblock : ∀ i, block v i ∈ sympPerp (L i) := by
    intro i
    rw [L46.mem_sympPerp]
    intro l hl
    let e : QV p (Fin n × Fin ninn) := fun jt => if jt.1 = i then l jt.2 else 0
    have he : e ∈ concat Lout L φ := by
      apply Submodule.mem_sup_left
      rw [innerSum, Submodule.mem_iInf]
      intro j
      rw [Submodule.mem_comap]
      by_cases hj : j = i
      · subst hj
        convert hl using 1
        funext t
        simp [blockMap, e]
      · convert (L j).zero_mem using 1
        funext t
        simp [blockMap, e, hj]
    have h0 := (L46.mem_sympPerp _ v).mp hv e he
    rw [L46.symp_blocks, Finset.sum_eq_single i] at h0
    · have hbe : block e i = l := by
        funext t
        simp [block, e]
      rw [hbe] at h0
      exact h0
    · intro j _ hj
      have : block e j = 0 := by
        funext t
        simp [block, e, hj]
      rw [this, map_zero, LinearMap.zero_apply]
    · intro h
      exact absurd (Finset.mem_univ i) h
  -- `L_i^{⊥sym} = L_i ⊕ φ_i(F_p^{2m})`
  have hdecomp : ∀ i, sympPerp (L i) = L i ⊔ LinearMap.range (φ i) := by
    intro i
    obtain ⟨hiso, hdim, -, himg, hinj⟩ := hφ i
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · exact sup_le hiso (by rintro _ ⟨y, rfl⟩; exact himg y)
    · have hinj' : Function.Injective (φ i) := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro y hy
        exact hinj y (by rw [LinearMap.mem_ker.mp hy]; exact (L i).zero_mem)
      have hdisj : L i ⊓ LinearMap.range (φ i) = ⊥ := by
        rw [Submodule.eq_bot_iff]
        rintro x ⟨hxL, ⟨y, rfl⟩⟩
        rw [hinj y hxL, map_zero]
      have hrange : Module.finrank (ZMod p) (LinearMap.range (φ i)) = 2 * m := by
        rw [LinearMap.finrank_range_of_inj hinj', L46.finrank_QV, Fintype.card_fin]
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq (L i) (LinearMap.range (φ i))
      rw [hdisj, finrank_bot, add_zero, hrange] at hsup
      rw [L46.finrank_sympPerp, Fintype.card_fin, hsup]
      simp only [Fintype.card_fin] at hdim
      omega
  -- decompose the blocks
  have hex : ∀ i, ∃ a ∈ L i, ∃ yi : QV p (Fin m), block v i = a + φ i yi := by
    intro i
    have h := hblock i
    rw [hdecomp i, Submodule.mem_sup] at h
    obtain ⟨a, ha, w, ⟨yi, rfl⟩, hsum⟩ := h
    exact ⟨a, ha, yi, hsum.symm⟩
  choose a ha yv hyv using hex
  set y : QV p (Fin n × Fin m) := fun iℓ => yv iℓ.1 iℓ.2 with hy
  have hblock_y : ∀ i, blockMap i y = yv i := fun i => by
    funext ℓ
    simp [blockMap, hy]
  have hPhi_block : ∀ (u : QV p (Fin n × Fin m)) i, block (PhiMap φ u) i = φ i (block u i) := by
    intro u i
    funext t
    simp [PhiMap, block, blockMap]
    rfl
  set A : QV p (Fin n × Fin ninn) := fun it => a it.1 it.2 with hA
  have hAin : A ∈ innerSum L := by
    rw [innerSum, Submodule.mem_iInf]
    intro i
    rw [Submodule.mem_comap]
    convert ha i using 1
    funext t
    simp [blockMap, hA]
  have hblock_y' : ∀ i, block y i = yv i := fun i => by
    funext ℓ
    simp [block, hy]
  have hv_eq : v = A + PhiMap φ y := by
    funext it
    obtain ⟨i, t⟩ := it
    have h1 := congrFun (hyv i) t
    have h2 := congrFun (hPhi_block y i) t
    simp only [block] at h1 h2
    rw [Pi.add_apply, h2, hblock_y' i]
    simpa [hA] using h1
  -- the outer part is symplectic-orthogonal to the outer code
  have hysymp : y ∈ sympPerp Lout := by
    rw [L46.mem_sympPerp]
    intro u hu
    have hPu : PhiMap φ u ∈ concat Lout L φ :=
      Submodule.mem_sup_right (Submodule.mem_map_of_mem hu)
    have h0 := (L46.mem_sympPerp _ v).mp hv _ hPu
    rw [L46.symp_blocks] at h0
    rw [L46.symp_blocks]
    have hterm : ∀ i, symp (block (PhiMap φ u) i) (block v i) = symp (block u i) (block y i) := by
      intro i
      rw [hPhi_block, hyv i, map_add]
      have h1 : symp (φ i (block u i)) (a i) = 0 := by
        rw [L46.symp_antisymm]
        have := (L46.mem_sympPerp _ _).mp ((hφ i).2.2.2.1 (block u i)) (a i) (ha i)
        rw [this, neg_zero]
      rw [h1, zero_add, (hφ i).2.2.1, hblock_y']
    simp_rw [hterm] at h0
    exact h0
  have hynot : y ∉ Lout := by
    intro hyL
    apply hvL
    rw [hv_eq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hAin)
      (Submodule.mem_sup_right (Submodule.mem_map_of_mem hyL))
  have hwy := hout y hysymp hynot
  -- every block in the outer support carries a nontrivial inner logical
  have hblockwt : ∀ i ∈ blockSupp y, δinn * ninn ≤ (wt (block v i) : ℝ) := by
    intro i hi
    apply hinn i (block v i) (hblock i)
    intro hmem
    have h1 : φ i (yv i) ∈ L i := by
      have := Submodule.sub_mem _ hmem (ha i)
      rwa [hyv i, add_sub_cancel_left] at this
    have h2 := (hφ i).2.2.2.2 _ h1
    unfold blockSupp at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hi (by rw [hblock_y', h2])
  have hwt : (wt v : ℝ) = ∑ i, (wt (block v i) : ℝ) := by
    unfold wt
    rw [Finset.card_filter, Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [hwt]
  calc δout * δinn * (n * ninn) = (δout * n) * (δinn * ninn) := by ring
    _ ≤ (wtBlk y : ℝ) * (δinn * ninn) := mul_le_mul_of_nonneg_right hwy (by positivity)
    _ = ∑ _i ∈ blockSupp y, δinn * (ninn : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        rfl
    _ ≤ ∑ i ∈ blockSupp y, (wt (block v i) : ℝ) := Finset.sum_le_sum hblockwt
    _ ≤ ∑ i, (wt (block v i) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => Nat.cast_nonneg _)
