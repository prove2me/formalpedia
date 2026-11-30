-- Prove2me | solution 1 for StengelZeroSum.Supplement.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-11-29T13:02:58.146467+00:00
-- url     : https://prove2.me/submissions/fc7bbf64-d7bf-4e58-b6c3-44635d6581f3

import Mathlib
open Matrix
open Filter Topology

theorem solution {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (A B : Matrix (Fin m) (Fin n) ℝ)
    (hB : ∀ i j, 0 < B i j) :
    ∃ (x : Fin n → ℝ) (y : Fin m → ℝ) (v : ℝ),
      (0 ≤ x ∧ ∑ j, x j = 1) ∧ (0 ≤ y ∧ ∑ i, y i = 1) ∧
      (∀ i, (A *ᵥ x) i ≤ (B *ᵥ x) i * v) ∧ (∀ j, v * (y ᵥ* B) j ≤ (y ᵥ* A) j) := by
  classical
  -- ## Basic positivity
  have hsum_pos : ∀ {k : ℕ} (u : Fin k → ℝ), u ∈ stdSimplex ℝ (Fin k) → ∃ j, 0 < u j := by
    intro k u hu
    by_contra h
    push Not at h
    have h0 : ∑ j, u j = 0 := Finset.sum_eq_zero fun j _ => le_antisymm (h j) (hu.1 j)
    rw [hu.2] at h0
    exact one_ne_zero h0
  have hBx_pos : ∀ (x : Fin n → ℝ), x ∈ stdSimplex ℝ (Fin n) → ∀ i, 0 < (B *ᵥ x) i := by
    intro x hx i
    obtain ⟨j0, hj0⟩ := hsum_pos x hx
    rw [Matrix.mulVec_apply_eq_sum]
    have h2 : B i j0 * x j0 ≤ ∑ j, B i j * x j :=
      Finset.single_le_sum (fun j _ => mul_nonneg (le_of_lt (hB i j)) (hx.1 j)) (Finset.mem_univ j0)
    have h3 : 0 < B i j0 * x j0 := mul_pos (hB i j0) hj0
    linarith
  have hyB_pos : ∀ (y : Fin m → ℝ), y ∈ stdSimplex ℝ (Fin m) → ∀ j, 0 < (y ᵥ* B) j := by
    intro y hy j
    obtain ⟨i0, hi0⟩ := hsum_pos y hy
    rw [Matrix.vecMul_apply_eq_sum]
    have h2 : y i0 * B i0 j ≤ ∑ i, y i * B i j :=
      Finset.single_le_sum (fun i _ => mul_nonneg (hy.1 i) (le_of_lt (hB i j))) (Finset.mem_univ i0)
    have h3 : 0 < y i0 * B i0 j := mul_pos hi0 (hB i0 j)
    linarith
  have hdotB_pos : ∀ (x : Fin n → ℝ) (y : Fin m → ℝ), x ∈ stdSimplex ℝ (Fin n) →
      y ∈ stdSimplex ℝ (Fin m) → 0 < y ⬝ᵥ (B *ᵥ x) := by
    intro x y hx hy
    obtain ⟨i0, hi0⟩ := hsum_pos y hy
    have h2 : y i0 * (B *ᵥ x) i0 ≤ y ⬝ᵥ (B *ᵥ x) :=
      Finset.single_le_sum (fun i _ => mul_nonneg (hy.1 i) (le_of_lt (hBx_pos x hx i))) (Finset.mem_univ i0)
    have h3 : 0 < y i0 * (B *ᵥ x) i0 := mul_pos hi0 (hBx_pos x hx i0)
    linarith
  -- ## The alternative lemma
  have alt : ∀ lam : ℝ,
      (∃ x : Fin n → ℝ, x ∈ stdSimplex ℝ (Fin n) ∧ ∀ i, (A *ᵥ x) i ≤ lam * (B *ᵥ x) i) ∨
      (∃ y : Fin m → ℝ, y ∈ stdSimplex ℝ (Fin m) ∧ ∀ j, lam * (y ᵥ* B) j ≤ (y ᵥ* A) j) := by
    intro lam
    by_cases hQ : ∃ y : Fin m → ℝ, y ∈ stdSimplex ℝ (Fin m) ∧ ∀ j, lam * (y ᵥ* B) j ≤ (y ᵥ* A) j
    · exact Or.inr hQ
    · refine Or.inl ?_
      have hneg : ∀ y : Fin m → ℝ, y ∈ stdSimplex ℝ (Fin m) →
          ∃ j, (y ᵥ* A) j - lam * (y ᵥ* B) j < 0 := by
        intro y hy
        by_contra hcon
        push Not at hcon
        exact hQ ⟨y, hy, fun j => by linarith [hcon j]⟩
      set M : Matrix (Fin m) (Fin n) ℝ := A - lam • B with hM
      set K : Set (Fin n → ℝ) := M.vecMulLinear '' stdSimplex ℝ (Fin m) with hK
      have hKconv : Convex ℝ K := (convex_stdSimplex ℝ (Fin m)).linear_image M.vecMulLinear
      have hKcomp : IsCompact K := (isCompact_stdSimplex ℝ (Fin m)).image
        (LinearMap.continuous_of_finiteDimensional M.vecMulLinear)
      have hdisj : Disjoint K (Set.Ici (0 : Fin n → ℝ)) := by
        rw [Set.disjoint_left]
        rintro z ⟨y, hy, rfl⟩ hz
        obtain ⟨j, hj⟩ := hneg y hy
        have hval : (y ᵥ* M) j = (y ᵥ* A) j - lam * (y ᵥ* B) j := by
          rw [hM, Matrix.vecMul_sub, Matrix.vecMul_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have hzj : 0 ≤ (y ᵥ* M) j := hz j
        rw [hval] at hzj
        linarith
      obtain ⟨f, u, v, hfK, huv, hfv⟩ :=
        geometric_hahn_banach_compact_closed hKconv hKcomp (convex_Ici (0 : Fin n → ℝ))
          (isClosed_Ici) hdisj
      have hv0 : v < 0 := by
        have h := hfv 0 (Set.mem_Ici.mpr (le_refl 0))
        simpa using h
      have hfe : ∀ j, 0 ≤ f (fun k : Fin n => if j = k then (1 : ℝ) else 0) := by
        intro j
        set g : Fin n → ℝ := fun k => if j = k then (1 : ℝ) else 0 with hg
        by_contra hcon
        have hnegj : f g < 0 := lt_of_not_ge hcon
        have htpos : 0 < (v - 1) / f g := div_pos_of_neg_of_neg (by linarith) hnegj
        have hg0 : 0 ≤ g := by
          rw [hg]
          intro k
          dsimp only
          split_ifs <;> norm_num
        have hmem : ((v - 1) / f g) • g ∈ Set.Ici (0 : Fin n → ℝ) := by
          rw [Set.mem_Ici]
          intro l
          show (0 : ℝ) ≤ (((v - 1) / f g) • g) l
          rw [Pi.smul_apply, smul_eq_mul]
          exact mul_nonneg (le_of_lt htpos) (hg0 l)
        have h := hfv _ hmem
        rw [map_smul] at h
        have hfg : f g ≠ 0 := ne_of_lt hnegj
        have hcalc : ((v - 1) / f g) * f g = v - 1 := by
          field_simp
        rw [smul_eq_mul, hcalc] at h
        linarith
      set x : Fin n → ℝ := fun j => f (fun k : Fin n => if j = k then (1 : ℝ) else 0) with hxdef
      have hfx : ∀ z : Fin n → ℝ, f z = x ⬝ᵥ z := by
        intro z
        have hpi := LinearMap.pi_apply_eq_sum_univ f.toLinearMap z
        rw [show f z = f.toLinearMap z from rfl, hpi, dotProduct]
        simp only [smul_eq_mul, hxdef]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      have hx0 : 0 ≤ x := hfe
      have hcomp : ∀ i, (A *ᵥ x) i - lam * (B *ᵥ x) i < 0 := by
        intro i
        have hy : Pi.single i (1 : ℝ) ∈ stdSimplex ℝ (Fin m) := single_mem_stdSimplex ℝ i
        have hmemK : (Pi.single i (1 : ℝ)) ᵥ* M ∈ K := ⟨_, hy, rfl⟩
        have hlt := hfK _ hmemK
        have hlt2 : f ((Pi.single i (1 : ℝ)) ᵥ* M) < 0 := lt_trans hlt (lt_trans huv hv0)
        have hval : f ((Pi.single i (1 : ℝ)) ᵥ* M) = (A *ᵥ x) i - lam * (B *ᵥ x) i := by
          rw [hfx, Matrix.single_vecMul, one_smul]
          rw [show x ⬝ᵥ M.row i = (M *ᵥ x) i from by rw [dotProduct_comm, Matrix.mulVec_apply]]
          rw [hM, Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rwa [hval] at hlt2
      have hxne : x ≠ 0 := by
        intro hzero
        have h := hcomp ⟨0, hm⟩
        rw [hzero] at h
        simp at h
      have hxsum : 0 < ∑ j, x j := by
        have hnn : 0 ≤ ∑ j, x j := Finset.sum_nonneg fun j _ => hx0 j
        rcases lt_or_eq_of_le hnn with h | h
        · exact h
        · exact absurd (by
            funext j
            exact le_antisymm (le_of_eq ((Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hx0 l)).mp
              h.symm j (Finset.mem_univ j))) (hx0 j)) hxne
      refine ⟨(∑ j, x j)⁻¹ • x, ?_, ?_⟩
      · refine ⟨fun j => ?_, ?_⟩
        · rw [Pi.smul_apply, smul_eq_mul]
          exact mul_nonneg (inv_nonneg.2 (le_of_lt hxsum)) (hx0 j)
        · calc ∑ j, ((∑ j', x j')⁻¹ • x) j = (∑ j', x j')⁻¹ * ∑ j, x j := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul]
            _ = 1 := by rw [inv_mul_cancel₀ (ne_of_gt hxsum)]
      · intro i
        have h := hcomp i
        rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]
        have ht : 0 < (∑ j, x j)⁻¹ := inv_pos.2 hxsum
        nlinarith [h, ht]
  -- ## The value predicates
  let P : ℝ → Prop := fun lam => ∃ x : Fin n → ℝ, x ∈ stdSimplex ℝ (Fin n) ∧
    ∀ i, (A *ᵥ x) i ≤ lam * (B *ᵥ x) i
  let Q : ℝ → Prop := fun lam => ∃ y : Fin m → ℝ, y ∈ stdSimplex ℝ (Fin m) ∧
    ∀ j, lam * (y ᵥ* B) j ≤ (y ᵥ* A) j
  have hPalt : ∀ lam, P lam ∨ Q lam := fun lam => alt lam
  set C : ℝ := ∑ i, ∑ j, ((|A i j| + 1) * ((B i j)⁻¹ + 1)) with hC
  have hCpos : 0 < C := by
    rw [hC]
    refine Finset.sum_pos (fun i _ => Finset.sum_pos (fun j _ => ?_)
      ⟨(⟨0, hn⟩ : Fin n), Finset.mem_univ _⟩) ⟨(⟨0, hm⟩ : Fin m), Finset.mem_univ _⟩
    exact mul_pos (by positivity) (by have := hB i j; positivity)
  have hbound : ∀ i j, |A i j| ≤ C * B i j := by
    intro i j
    have hterm : (|A i j| + 1) * ((B i j)⁻¹ + 1) ≤ C := by
      rw [hC]
      have h1 : (|A i j| + 1) * ((B i j)⁻¹ + 1) ≤
          ∑ j', (|A i j'| + 1) * ((B i j')⁻¹ + 1) :=
        Finset.single_le_sum (f := fun j' : Fin n => (|A i j'| + 1) * ((B i j')⁻¹ + 1))
          (fun j' _ => mul_nonneg (by positivity :
            (0:ℝ) ≤ |A i j'| + 1) (by have h := hB i j'; have := inv_pos.2 h; linarith))
          (Finset.mem_univ j)
      exact le_trans h1 (Finset.single_le_sum
        (f := fun i' : Fin m => ∑ j' : Fin n, (|A i' j'| + 1) * ((B i' j')⁻¹ + 1))
        (fun i' _ => Finset.sum_nonneg (fun j' _ => mul_nonneg (by positivity :
          (0:ℝ) ≤ |A i' j'| + 1) (by have h := hB i' j'; have := inv_pos.2 h; linarith)))
        (Finset.mem_univ i))
    have h2 : (|A i j| + 1) * ((B i j)⁻¹ + 1) * B i j ≤ C * B i j :=
      mul_le_mul_of_nonneg_right hterm (le_of_lt (hB i j))
    have h3 : (|A i j| + 1) * ((B i j)⁻¹ + 1) * B i j = (|A i j| + 1) * (1 + B i j) := by
      have hBne : B i j ≠ 0 := ne_of_gt (hB i j)
      have hstep : ((B i j)⁻¹ + 1) * B i j = 1 + B i j := by
        rw [add_mul, one_mul, inv_mul_cancel₀ hBne]
      calc (|A i j| + 1) * ((B i j)⁻¹ + 1) * B i j
          = (|A i j| + 1) * (((B i j)⁻¹ + 1) * B i j) := by ring
        _ = (|A i j| + 1) * (1 + B i j) := by rw [hstep]
    have h4 : |A i j| ≤ (|A i j| + 1) * (1 + B i j) := by
      have hb : 0 < B i j := hB i j
      have ha : 0 ≤ |A i j| := abs_nonneg _
      nlinarith [mul_nonneg ha (le_of_lt hb)]
    linarith [h2, h3.le, h3.ge, h4]
  have hP_C : P C := by
    refine ⟨(Pi.single (⟨0, hn⟩ : Fin n) (1 : ℝ)), single_mem_stdSimplex ℝ (⟨0, hn⟩ : Fin n), ?_⟩
    intro i
    rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one]
    show A i (⟨0, hn⟩ : Fin n) ≤ C * B i (⟨0, hn⟩ : Fin n)
    have h := hbound i (⟨0, hn⟩ : Fin n)
    have h2 : A i (⟨0, hn⟩ : Fin n) ≤ |A i (⟨0, hn⟩ : Fin n)| := le_abs_self _
    linarith [h, h2]
  have hQ_C : Q (-C) := by
    refine ⟨Pi.single (⟨0, hm⟩ : Fin m) (1 : ℝ), single_mem_stdSimplex ℝ (⟨0, hm⟩ : Fin m), ?_⟩
    intro j
    rw [Matrix.single_vecMul, one_smul, Matrix.single_vecMul, one_smul]
    show -C * B (⟨0, hm⟩ : Fin m) j ≤ A (⟨0, hm⟩ : Fin m) j
    have h := hbound (⟨0, hm⟩ : Fin m) j
    have h2 : A (⟨0, hm⟩ : Fin m) j ≤ |A (⟨0, hm⟩ : Fin m) j| := le_abs_self _
    have h3 : -|A (⟨0, hm⟩ : Fin m) j| ≤ A (⟨0, hm⟩ : Fin m) j := neg_abs_le _
    linarith [h, h2, h3]
  have hPQ : ∀ lam mu : ℝ, P lam → Q mu → mu ≤ lam := by
    rintro lam mu ⟨x, hxΔ, hx⟩ ⟨y, hyΔ, hy⟩
    have hpos := hdotB_pos x y hxΔ hyΔ
    have h1 : y ⬝ᵥ (A *ᵥ x) ≤ lam * (y ⬝ᵥ (B *ᵥ x)) := by
      rw [show y ⬝ᵥ (A *ᵥ x) = ∑ i, y i * (A *ᵥ x) i from rfl,
        show y ⬝ᵥ (B *ᵥ x) = ∑ i, y i * (B *ᵥ x) i from rfl, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hyi : 0 ≤ y i := hyΔ.1 i
      have h := mul_le_mul_of_nonneg_left (hx i) hyi
      linarith [h]
    have h2 : mu * (y ⬝ᵥ (B *ᵥ x)) ≤ y ⬝ᵥ (A *ᵥ x) := by
      have hBx : y ⬝ᵥ (B *ᵥ x) = x ⬝ᵥ (y ᵥ* B) := by
        rw [Matrix.dotProduct_mulVec, dotProduct_comm]
      have hAx : y ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (y ᵥ* A) := by
        rw [Matrix.dotProduct_mulVec, dotProduct_comm]
      rw [hBx, hAx, show x ⬝ᵥ (y ᵥ* B) = ∑ j, x j * (y ᵥ* B) j from rfl,
        show x ⬝ᵥ (y ᵥ* A) = ∑ j, x j * (y ᵥ* A) j from rfl, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hxj : 0 ≤ x j := hxΔ.1 j
      have h := mul_le_mul_of_nonneg_left (hy j) hxj
      linarith [h]
    nlinarith [h1, h2, hpos]
  set VQ : Set ℝ := {lam | Q lam} with hVQ
  have hVQ_down : ∀ mu ∈ VQ, ∀ lam : ℝ, lam ≤ mu → lam ∈ VQ := by
    rintro mu ⟨y, hy, hineq⟩ lam hlam
    refine ⟨y, hy, fun j => ?_⟩
    have h1 := hineq j
    have h2 : lam * (y ᵥ* B) j ≤ mu * (y ᵥ* B) j :=
      mul_le_mul_of_nonneg_right hlam (le_of_lt (hyB_pos y hy j))
    linarith
  have hVQ_ne : VQ.Nonempty := ⟨-C, hQ_C⟩
  have hVQ_bdd : BddAbove VQ := ⟨C, fun mu hmu => hPQ C mu hP_C hmu⟩
  set vos : ℝ := sSup VQ with hvos
  have hQ_lam : ∀ k : ℕ, Q (vos - 1 / ((k : ℝ) + 1)) := by
    intro k
    have hpos : 0 < 1 / ((k : ℝ) + 1) := by positivity
    have hlt : vos - 1 / ((k : ℝ) + 1) < vos := by linarith
    obtain ⟨b, hbVQ, hbgt⟩ := (lt_csSup_iff hVQ_bdd hVQ_ne).mp hlt
    exact hVQ_down b hbVQ _ (le_of_lt hbgt)
  have hQ_sup : Q vos := by
    have hQ' : ∀ k : ℕ, ∃ y : Fin m → ℝ, y ∈ stdSimplex ℝ (Fin m) ∧
        ∀ j, (vos - 1 / ((k : ℝ) + 1)) * (y ᵥ* B) j ≤ (y ᵥ* A) j := hQ_lam
    choose y hyΔ hyineq using hQ'
    obtain ⟨y0, hy0Δ, φ, hφmono, hφtend⟩ :=
      (isCompact_stdSimplex ℝ (Fin m)).tendsto_subseq hyΔ
    have hy_comp : ∀ i, Tendsto (fun k => y (φ k) i) atTop (𝓝 (y0 i)) := fun i =>
      (tendsto_pi_nhds.mp hφtend) i
    have hlam : Tendsto (fun k => vos - 1 / (((φ k : ℕ) : ℝ) + 1)) atTop (𝓝 vos) := by
      have hc : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hconst : Tendsto (fun _ : ℕ => vos) atTop (𝓝 vos) := tendsto_const_nhds
      have hsub : Tendsto (fun k : ℕ => vos - 1 / (((φ k : ℕ) : ℝ) + 1)) atTop (𝓝 (vos - 0)) :=
        hconst.sub (hc.comp hφmono.tendsto_atTop)
      simpa using hsub
    have hrow : ∀ (l : Fin n), Tendsto (fun k => (y (φ k) ᵥ* B) l) atTop (𝓝 ((y0 ᵥ* B) l)) := by
      intro l
      have hfun : (fun k => (y (φ k) ᵥ* B) l) = fun k => ∑ i, y (φ k) i * B i l := by
        funext k; rw [Matrix.vecMul_apply_eq_sum]
      rw [hfun]
      exact tendsto_finset_sum _ fun i _ => (hy_comp i).mul tendsto_const_nhds
    have hrowA : ∀ (l : Fin n), Tendsto (fun k => (y (φ k) ᵥ* A) l) atTop (𝓝 ((y0 ᵥ* A) l)) := by
      intro l
      have hfun : (fun k => (y (φ k) ᵥ* A) l) = fun k => ∑ i, y (φ k) i * A i l := by
        funext k; rw [Matrix.vecMul_apply_eq_sum]
      rw [hfun]
      exact tendsto_finset_sum _ fun i _ => (hy_comp i).mul tendsto_const_nhds
    exact ⟨y0, hy0Δ, fun j =>
      le_of_tendsto_of_tendsto (hlam.mul (hrow j)) (hrowA j)
        (Eventually.of_forall fun k => hyineq (φ k) j)⟩
  have hP_lam : ∀ k : ℕ, P (vos + 1 / ((k : ℝ) + 1)) := by
    intro k
    by_contra hcon
    have hQ' : Q (vos + 1 / ((k : ℝ) + 1)) := (hPalt _).resolve_left hcon
    have hle : vos + 1 / ((k : ℝ) + 1) ≤ vos := le_csSup hVQ_bdd hQ'
    have hpos : 0 < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  have hP_sup : P vos := by
    have hP' : ∀ k : ℕ, ∃ x : Fin n → ℝ, x ∈ stdSimplex ℝ (Fin n) ∧
        ∀ i, (A *ᵥ x) i ≤ (vos + 1 / ((k : ℝ) + 1)) * (B *ᵥ x) i := hP_lam
    choose x hxΔ hxineq using hP'
    obtain ⟨x0, hx0Δ, φ, hφmono, hφtend⟩ :=
      (isCompact_stdSimplex ℝ (Fin n)).tendsto_subseq hxΔ
    have hx_comp : ∀ i, Tendsto (fun k => x (φ k) i) atTop (𝓝 (x0 i)) := fun i =>
      (tendsto_pi_nhds.mp hφtend) i
    have hlam : Tendsto (fun k => vos + 1 / (((φ k : ℕ) : ℝ) + 1)) atTop (𝓝 vos) := by
      have hc : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hconst : Tendsto (fun _ : ℕ => vos) atTop (𝓝 vos) := tendsto_const_nhds
      have hsum : Tendsto (fun k : ℕ => vos + 1 / (((φ k : ℕ) : ℝ) + 1)) atTop (𝓝 (vos + 0)) :=
        hconst.add (hc.comp hφmono.tendsto_atTop)
      simpa using hsum
    have hcol : ∀ (l : Fin m), Tendsto (fun k => (A *ᵥ (x (φ k))) l) atTop (𝓝 ((A *ᵥ x0) l)) := by
      intro l
      have hfun : (fun k => (A *ᵥ (x (φ k))) l) = fun k => ∑ i, A l i * x (φ k) i := by
        funext k; rw [Matrix.mulVec_apply_eq_sum]
      rw [hfun]
      exact tendsto_finset_sum _ fun i _ => tendsto_const_nhds.mul (hx_comp i)
    have hcolB : ∀ (l : Fin m), Tendsto (fun k => (B *ᵥ (x (φ k))) l) atTop (𝓝 ((B *ᵥ x0) l)) := by
      intro l
      have hfun : (fun k => (B *ᵥ (x (φ k))) l) = fun k => ∑ i, B l i * x (φ k) i := by
        funext k; rw [Matrix.mulVec_apply_eq_sum]
      rw [hfun]
      exact tendsto_finset_sum _ fun i _ => tendsto_const_nhds.mul (hx_comp i)
    exact ⟨x0, hx0Δ, fun i =>
      le_of_tendsto_of_tendsto (hcol i) (hlam.mul (hcolB i))
        (Eventually.of_forall fun k => hxineq (φ k) i)⟩
  -- ## Assembly
  obtain ⟨x0, hx0Δ, hx0ineq⟩ := hP_sup
  obtain ⟨y0, hy0Δ, hy0ineq⟩ := hQ_sup
  refine ⟨x0, y0, vos, ⟨hx0Δ.1, hx0Δ.2⟩, ⟨hy0Δ.1, hy0Δ.2⟩, ?_, ?_⟩
  · intro i
    have h := hx0ineq i
    linarith
  · intro j
    have h := hy0ineq j
    linarith
