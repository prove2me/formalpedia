-- Prove2me | solution 1 for WiesemannRMDP.SRect.Supplement.lemma_B_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:21:53.533334+00:00
-- url     : https://prove2.me/submissions/80643959-d7cb-4113-9e0f-e98866192b12

import Mathlib
import Definitions.hex_17.hex_46.Def_FoundationsML_ReinforcementLearning_IsPolicy
import Definitions.hex_fd.hex_8b.Def_WiesemannRMDP_SRect_Model
import Definitions.hex_d8.hex_bd.Def_WiesemannRMDP_SRect_Supplement_Chains
import Definitions.hex_ae.hex_d6.Def_WiesemannRMDP_SRect_Supplement_Inference

open MeasureTheory ProbabilityTheory Filter FoundationsML.ReinforcementLearning Matrix
open scoped Topology ENNReal

open WiesemannRMDP
open WiesemannRMDP.SRect
open WiesemannRMDP.SRect.Supplement

open WiesemannRMDP.SRect

/-- Lemma B.2 (Wiesemann, Kuhn & Rustem, *Robust Markov Decision Processes*, Optimization Online
2610, revision of February 9, 2012, p. 47): if the MDP satisfies assumptions (A2) and (A3'), then
the Markov chain defined through (45) satisfies the conditions (C1)–(C4) of Theorem B.1.

The chain (45) has state set `X = {(s, a) : π0(a|s) > 0}`, parameter set `Θ = int Ξ0` and
transition probabilities `p_{xy}(θ) = p^θ(s'|s, a) π0(a'|s')`; (C1)–(C4) are
`BillingsleyConditions`.

**Formalization Note.** The structural model (§5.1, p. 29) is a `Model` satisfying the standing
assumptions (3) of §2.1 (`Model.Standing`); its reward and discount conjuncts play no role here.
The historical policy `π0` is a stationary randomized policy. -/
theorem solution {St Act : Type*} [Fintype St] [DecidableEq St] [Fintype Act]
    [DecidableEq Act] [Nonempty St] [Nonempty Act] {q L : ℕ} (M : Model St Act q L)
    (hM : M.Standing) (π0 : St → Act → ℝ) (hπ0 : IsPolicy π0)
    (hA2 : A2 M π0) (hA3' : A3' M π0) :
    BillingsleyConditions M π0 := by
      have hKer : ∀ ξ ∈ M.Xi, IsTransitionKernel (M.pXi ξ) := hM.2.2.2.1
      have hint : interior M.Xi ⊆ M.Xi := interior_subset
      -- linear form
      have hlin : ∀ (s : St) (a : Act) (s' : St), ∃ ℓ : (Fin q → ℝ) →L[ℝ] ℝ,
          (∀ θ, ℓ θ = (M.K s a *ᵥ θ) s') := by
        intro s a s'
        refine ⟨LinearMap.toContinuousLinearMap ((LinearMap.proj s').comp (Matrix.mulVecLin (M.K s a))), ?_⟩
        intro θ
        rfl
      -- affine vanishing lemma
      have hvan : ∀ θ ∈ interior M.Xi, ∀ s a s', M.pXi θ s a s' = 0 → ∀ ζ, M.pXi ζ s a s' = 0 := by
        intro θ hθ s a s' h0 ζ
        have hK : ∀ j, M.K s a s' j = 0 := by
          intro j
          have hev : ∀ᶠ t in 𝓝 (0:ℝ), θ + t • (Pi.single j (1:ℝ) : Fin q → ℝ) ∈ M.Xi := by
            have hc : Continuous fun t : ℝ => θ + t • (Pi.single j (1:ℝ) : Fin q → ℝ) := by
              fun_prop
            have ht : Tendsto (fun t : ℝ => θ + t • (Pi.single j (1:ℝ) : Fin q → ℝ)) (𝓝 0) (𝓝 θ) := by
              have := hc.tendsto 0
              simpa using this
            exact ht.eventually (mem_interior_iff_mem_nhds.mp hθ)
          have hval : ∀ t : ℝ, M.pXi (θ + t • (Pi.single j (1:ℝ) : Fin q → ℝ)) s a s' = t * M.K s a s' j := by
            intro t
            have : M.pXi θ s a s' = M.k s a s' + (M.K s a *ᵥ θ) s' := rfl
            show M.k s a s' + (M.K s a *ᵥ (θ + t • (Pi.single j (1:ℝ) : Fin q → ℝ))) s' = _
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_single_one]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply]
            linarith
          obtain ⟨t1, ht1, ht1'⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
            (self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ 𝓝[>] 0)).exists
          obtain ⟨t2, ht2, ht2'⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
            (self_mem_nhdsWithin : Set.Iio (0:ℝ) ∈ 𝓝[<] 0)).exists
          have e1 := ((hKer _ ht1) s a).1 s'
          have e2 := ((hKer _ ht2) s a).1 s'
          rw [hval] at e1 e2
          have p1 : (0:ℝ) < t1 := ht1'
          have p2 : t2 < (0:ℝ) := ht2'
          have a1 : 0 ≤ M.K s a s' j := by
            by_contra hneg; rw [not_le] at hneg; nlinarith
          have a2 : M.K s a s' j ≤ 0 := by
            by_contra hneg; rw [not_le] at hneg; nlinarith
          linarith
        have hz : ∀ η : Fin q → ℝ, (M.K s a *ᵥ η) s' = 0 := by
          intro η
          simp [Matrix.mulVec, dotProduct, hK]
        have e : M.pXi θ s a s' = M.k s a s' + (M.K s a *ᵥ θ) s' := rfl
        show M.k s a s' + (M.K s a *ᵥ ζ) s' = 0
        rw [hz] at e ⊢
        linarith
      have hpos : ∀ θ ∈ interior M.Xi, ∀ ξ ∈ M.Xi, ∀ s a s', 0 < M.pXi ξ s a s' → 0 < M.pXi θ s a s' := by
        intro θ hθ ξ hξ s a s' h
        rcases (((hKer θ (hint hθ)) s a).1 s').lt_or_eq with h' | h'
        · exact h'
        · exact absurd (hvan θ hθ s a s' h'.symm ξ) (ne_of_gt h)
      have hform : ∀ x y : SAState π0, ∃ ℓ : (Fin q → ℝ) →L[ℝ] ℝ,
          (fun θ => saKernel M π0 θ x y) = (fun θ => (M.k x.1.1 x.1.2 y.1.1 + ℓ θ) * π0 y.1.1 y.1.2) ∧
          ∀ u, ℓ (Pi.single u 1) = M.K x.1.1 x.1.2 y.1.1 u := by
        intro x y
        obtain ⟨ℓ, hℓ⟩ := hlin x.1.1 x.1.2 y.1.1
        refine ⟨ℓ, ?_, ?_⟩
        · funext θ
          rw [hℓ]
          rfl
        · intro u
          rw [hℓ, Matrix.mulVec_single_one]
          rfl
      have hch : ∀ s, ∃ a, 0 < π0 s a := by
        intro s
        have h1 := (hπ0 s).2
        have : ∑ a : Act, (0:ℝ) < ∑ a : Act, π0 s a := by simp [h1]
        obtain ⟨a, _, ha⟩ := Finset.exists_lt_of_sum_lt this
        exact ⟨a, ha⟩
      choose ach hach using hch
      refine ⟨?_, ?_, ?_, ?_⟩
      · -- C1
        intro x y
        obtain ⟨ℓ, hf, -⟩ := hform x y
        rw [hf]
        apply ContDiff.contDiffOn
        exact (contDiff_const.add ℓ.contDiff).mul contDiff_const
      · -- C2
        refine ⟨{xy | ∀ θ ∈ interior M.Xi, 0 < saKernel M π0 θ xy.1 xy.2}, ?_⟩
        intro θ hθ
        ext xy
        simp only [Set.mem_ofPred_eq]
        constructor
        · intro h θ' hθ'
          have hy : 0 < π0 xy.2.1.1 xy.2.1.2 := xy.2.2
          have h1 : 0 < M.pXi θ xy.1.1.1 xy.1.1.2 xy.2.1.1 := by
            have : saKernel M π0 θ xy.1 xy.2 = M.pXi θ xy.1.1.1 xy.1.1.2 xy.2.1.1 * π0 xy.2.1.1 xy.2.1.2 := rfl
            rw [this] at h
            exact pos_of_mul_pos_left h hy.le
          have h2 := hpos θ' hθ' θ (hint hθ) _ _ _ h1
          show 0 < M.pXi θ' xy.1.1.1 xy.1.1.2 xy.2.1.1 * π0 xy.2.1.1 xy.2.1.2
          exact mul_pos h2 hy
        · intro h
          exact h θ hθ
      · -- C3
        intro θ hθ
        have hJ : ∀ xy u, saJacobian M π0 θ xy u = M.K xy.1.1.1 xy.1.1.2 xy.2.1.1 u * π0 xy.2.1.1 xy.2.1.2 := by
          intro xy u
          obtain ⟨ℓ, hf, hℓ⟩ := hform xy.1 xy.2
          show fderiv ℝ (fun θ' => saKernel M π0 θ' xy.1 xy.2) θ (Pi.single u 1) = _
          rw [hf]
          have hd : HasFDerivAt (fun θ' => (M.k xy.1.1.1 xy.1.1.2 xy.2.1.1 + ℓ θ') * π0 xy.2.1.1 xy.2.1.2)
              (π0 xy.2.1.1 xy.2.1.2 • ℓ) θ := (ℓ.hasFDerivAt.const_add _).mul_const _
          rw [hd.fderiv]
          simp [hℓ, mul_comm]
        let pt : {t : St × Act × St // 0 < π0 t.1 t.2.1} → SAState π0 × SAState π0 :=
          fun t => (⟨(t.1.1, t.1.2.1), t.2⟩, ⟨(t.1.2.2, ach t.1.2.2), hach _⟩)
        let B : Matrix {t : St × Act × St // 0 < π0 t.1 t.2.1} (SAState π0 × SAState π0) ℝ :=
          Matrix.of fun t xy => if xy = pt t then (π0 t.1.2.2 (ach t.1.2.2))⁻¹ else 0
        have hBJ : B * saJacobian M π0 θ = rowMatrix M π0 := by
          ext t u
          rw [Matrix.mul_apply]
          simp only [B, Matrix.of_apply, ite_mul, zero_mul]
          rw [Finset.sum_ite_eq' Finset.univ (pt t)]
          simp only [Finset.mem_univ, if_true, hJ]
          have hp : 0 < π0 t.1.2.2 (ach t.1.2.2) := hach _
          simp only [pt, rowMatrix, Matrix.of_apply]
          field_simp
        apply le_antisymm
        · simpa using Matrix.rank_le_card_width (saJacobian M π0 θ)
        · have := Matrix.rank_mul_le_right B (saJacobian M π0 θ)
          rw [hBJ] at this
          have hk : (rowMatrix M π0).rank = q := hA3'
          omega
      · -- C4
        intro θ hθ
        obtain ⟨ξ, hξ, hirr⟩ := hA2
        have hθX := hint hθ
        have hSnn : ∀ x y : SAState π0, 0 ≤ saKernel M π0 θ x y := by
          intro x y
          exact mul_nonneg (((hKer θ hθX) x.1.1 x.1.2).1 y.1.1) y.2.le
        have hpowNN : ∀ m (i j : SAState π0), 0 ≤ (saKernel M π0 θ ^ m) i j := by
          intro m
          induction m with
          | zero =>
            intro i j
            rw [pow_zero, Matrix.one_apply]
            split_ifs <;> norm_num
          | succ m ih =>
            intro i j
            rw [pow_succ, Matrix.mul_apply]
            exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (hSnn k j)
        have hPnn : ∀ s s', 0 ≤ M.Phat π0 ξ s s' := by
          intro s s'
          show 0 ≤ ∑ a : Act, π0 s a * M.pXi ξ s a s'
          exact Finset.sum_nonneg fun a _ => mul_nonneg ((hπ0 s).1 a) (((hKer ξ hξ) s a).1 s')
        have hclaim : ∀ m (s1 s' : St), 0 < (M.Phat π0 ξ ^ m) s1 s' →
            ∀ x : SAState π0, 0 < M.pXi θ x.1.1 x.1.2 s1 →
            ∀ y : SAState π0, y.1.1 = s' → 0 < (saKernel M π0 θ ^ (m + 1)) x y := by
          intro m
          induction m with
          | zero =>
            intro s1 s' h x hx y hy
            rw [pow_zero, Matrix.one_apply] at h
            have hs : s1 = s' := by
              by_contra hne
              rw [if_neg hne] at h
              exact lt_irrefl _ h
            rw [zero_add, pow_one]
            show 0 < M.pXi θ x.1.1 x.1.2 y.1.1 * π0 y.1.1 y.1.2
            rw [hy, ← hs]
            exact mul_pos hx (hs ▸ hy ▸ y.2)
          | succ m ih =>
            intro s1 s' h x hx y hy
            rw [pow_succ', Matrix.mul_apply] at h
            have h0 : ∑ s2 : St, (0:ℝ) < ∑ s2 : St, M.Phat π0 ξ s1 s2 * (M.Phat π0 ξ ^ m) s2 s' := by
              simpa using h
            obtain ⟨s2, _, hs2⟩ := Finset.exists_lt_of_sum_lt h0
            have hP1 : 0 < M.Phat π0 ξ s1 s2 := by
              rcases pos_and_pos_or_neg_and_neg_of_mul_pos hs2 with h' | h'
              · exact h'.1
              · exact absurd h'.1 (not_lt.mpr (hPnn _ _))
            have hP2 : 0 < (M.Phat π0 ξ ^ m) s2 s' := by
              rcases pos_and_pos_or_neg_and_neg_of_mul_pos hs2 with h' | h'
              · exact h'.2
              · exact absurd h'.1 (not_lt.mpr (hPnn _ _))
            have hP1' : ∑ a : Act, (0:ℝ) < ∑ a : Act, π0 s1 a * M.pXi ξ s1 a s2 := by
              rw [Finset.sum_const_zero]
              exact hP1
            obtain ⟨a1, _, ha1⟩ := Finset.exists_lt_of_sum_lt hP1'
            have hπa : 0 < π0 s1 a1 := by
              rcases pos_and_pos_or_neg_and_neg_of_mul_pos ha1 with h' | h'
              · exact h'.1
              · exact absurd h'.1 (not_lt.mpr ((hπ0 s1).1 a1))
            have hpa : 0 < M.pXi ξ s1 a1 s2 := by
              rcases pos_and_pos_or_neg_and_neg_of_mul_pos ha1 with h' | h'
              · exact h'.2
              · exact absurd h'.1 (not_lt.mpr ((hπ0 s1).1 a1))
            let x1 : SAState π0 := ⟨(s1, a1), hπa⟩
            have hx1 : 0 < M.pXi θ x1.1.1 x1.1.2 s2 := hpos θ hθ ξ hξ _ _ _ hpa
            have hrec := ih s2 s' hP2 x1 hx1 y hy
            rw [pow_succ', Matrix.mul_apply]
            have hxx1 : 0 < saKernel M π0 θ x x1 := mul_pos hx hπa
            calc (0:ℝ) < saKernel M π0 θ x x1 * (saKernel M π0 θ ^ (m + 1)) x1 y := mul_pos hxx1 hrec
              _ ≤ ∑ z, saKernel M π0 θ x z * (saKernel M π0 θ ^ (m + 1)) z y :=
                Finset.single_le_sum (f := fun z => saKernel M π0 θ x z * (saKernel M π0 θ ^ (m + 1)) z y)
                  (fun z _ => mul_nonneg (hSnn x z) (hpowNN _ z y)) (Finset.mem_univ x1)
        intro x y
        have hs1 : ∃ s1, 0 < M.pXi θ x.1.1 x.1.2 s1 := by
          have h1 := ((hKer θ hθX) x.1.1 x.1.2).2
          have : ∑ s : St, (0:ℝ) < ∑ s : St, M.pXi θ x.1.1 x.1.2 s := by simp [h1]
          obtain ⟨s, _, hs⟩ := Finset.exists_lt_of_sum_lt this
          exact ⟨s, hs⟩
        obtain ⟨s1, hs1⟩ := hs1
        obtain ⟨m, hm⟩ := hirr s1 y.1.1
        exact ⟨m + 1, hclaim m s1 y.1.1 hm x hs1 y rfl⟩
