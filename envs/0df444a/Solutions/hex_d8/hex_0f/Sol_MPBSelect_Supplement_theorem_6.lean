-- Prove2me | solution 1 for MPBSelect.Supplement.theorem_6
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:16:30.316694+00:00
-- url     : https://prove2.me/submissions/cc3c194f-9209-489a-8a47-0ddbcd9303fb

import Mathlib
import Definitions.hex_1b.hex_7a.Def_MPBSelect_Supplement_Favorable

open MPBSelect
open MPBSelect.Supplement

/-- **Theorem 6 (optimality conditions for (28) and (29)).**
Kim, Kim, Song, *Selection of the Most Probable Best*, arXiv:2207.07533v2, Theorem 6,
p.26, equation (30).

For every feasible allocation, optimality for the favorable-set accuracy problem and for the
false-negative problem is characterized, respectively, by the full global balance and the
`W^ACC` or `W^FN` pairwise balance on `Ξ ∪ Ξ^adv`. -/
theorem solution {k B : ℕ} (P : MPBSelect.Problem k B)
    (α : Fin k → Fin B → ℝ) (hα : α ∈ MPBSelect.feasibleSet k B) :
    (IsOptimalAcc P α ↔ GlobalBalanceAll P α ∧ PairwiseBalanceAcc P α) ∧
    (IsOptimalFN P α ↔ GlobalBalanceAll P α ∧ PairwiseBalanceFN P α) := by
      classical
      have memF : ∀ x : Fin k × Fin B, x ∈ favorablePairs P ↔ x.1 ≠ P.ib x.2 := by
        intro x
        simp only [favorablePairs, xiAdv, MPBSelect.Problem.Xi, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact h2
          · rw [h1]; exact fun h => h2 h.symm
        · intro h
          by_cases h1 : x.1 = P.istar
          · right; exact ⟨h1, fun h' => h (h1.trans h'.symm)⟩
          · left; exact ⟨h1, h⟩
      have hFeq : favorablePairs P = Finset.univ.filter (fun x : Fin k × Fin B => x.1 ≠ P.ib x.2) := by
        ext x; simp only [memF, Finset.mem_filter, Finset.mem_univ, true_and]
      have sumF : ∀ g : Fin k → Fin B → ℝ, ∑ x ∈ favorablePairs P, g x.1 x.2 =
          ∑ b, ∑ i ∈ Finset.univ.filter (fun i : Fin k => i ≠ P.ib b), g i b := by
        intro g
        rw [hFeq, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_filter]
      have colsplit : ∀ (g : Fin k → ℝ) (b : Fin B), ∑ i, g i =
          g (P.ib b) + ∑ i ∈ Finset.univ.filter (fun i : Fin k => i ≠ P.ib b), g i := by
        intro g b
        rw [Finset.filter_ne', Finset.add_sum_erase _ _ (Finset.mem_univ _)]
      have hntriv : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr P.two_le_k
      have dpos : ∀ i b, i ≠ P.ib b → 0 < (P.y i b - P.y (P.ib b) b) ^ 2 := by
        intro i b h
        have := P.ib_spec b i h
        exact pow_pos (sub_pos.mpr this) 2
      have fG : ∀ (w β : Fin k → Fin B → ℝ) (i : Fin k) (b : Fin B), w i b * P.G β i b =
          if 0 < β i b ∧ 0 < β (P.ib b) b then
            (w i b * (P.y i b - P.y (P.ib b) b) ^ 2 / 2) /
              (P.lam i b ^ 2 / β i b + P.lam (P.ib b) b ^ 2 / β (P.ib b) b) else 0 := by
        intro w β i b
        unfold MPBSelect.Problem.G
        split_ifs with h
        · rw [div_div, mul_div_assoc]
        · simp
      have fGval : ∀ (w β : Fin k → Fin B → ℝ) (i : Fin k) (b : Fin B) (X Y : ℝ),
          β i b = X → β (P.ib b) b = Y → 0 < X → 0 < Y → w i b * P.G β i b =
            (w i b * (P.y i b - P.y (P.ib b) b) ^ 2 / 2) /
              (P.lam i b ^ 2 / X + P.lam (P.ib b) b ^ 2 / Y) := by
        intro w β i b X Y h1 h2 hX hY
        rw [fG, if_pos ⟨by rw [h1]; exact hX, by rw [h2]; exact hY⟩, h1, h2]
      have Gcongr' : ∀ (β β' : Fin k → Fin B → ℝ) i b, β i b = β' i b →
          β (P.ib b) b = β' (P.ib b) b → P.G β i b = P.G β' i b := by
        intro β β' i b h1 h2; unfold MPBSelect.Problem.G; rw [h1, h2]
      have Ghom : ∀ (β : Fin k → Fin B → ℝ) (s : ℝ), 0 < s → ∀ i b,
          P.G (fun i b => s * β i b) i b = s * P.G β i b := by
        intro β s hs i b
        unfold MPBSelect.Problem.G
        simp only [mul_pos_iff_of_pos_left hs]
        split_ifs with h
        · have := h.1.ne'; have := h.2.ne'; have := hs.ne'
          have := (P.lam_pos i b).ne'
          have := (P.lam_pos (P.ib b) b).ne'
          field_simp
        · simp
      have Gpos : ∀ (β : Fin k → Fin B → ℝ) i b, 0 < P.G β i b → 0 < β i b ∧ 0 < β (P.ib b) b := by
        intro β i b h; unfold MPBSelect.Problem.G at h
        split_ifs at h with h'
        · exact h'
        · exact absurd h (lt_irrefl 0)
      have pairIneq : ∀ (C a d X Y X' Y' m : ℝ), 0 < C → 0 < a → 0 < d → 0 < X → 0 < Y → 0 ≤ X' →
          0 ≤ Y' → m ≤ (if 0 < X' ∧ 0 < Y' then C / (a / X' + d / Y') else 0) →
          m * (X + Y * (d / Y ^ 2 * (X ^ 2 / a))) ≤
            C / (a / X + d / Y) * (X' + Y' * (d / Y ^ 2 * (X ^ 2 / a))) := by
        intro C a d X Y X' Y' m hC ha hd hX hY hX' hY' hm
        have hν : 0 < X + Y * (d / Y ^ 2 * (X ^ 2 / a)) := by positivity
        have := hX.ne'; have := hY.ne'; have := ha.ne'; have := hd.ne'
        split_ifs at hm with h
        · obtain ⟨hX'p, hY'p⟩ := h
          have := hX'p.ne'; have := hY'p.ne'
          have hS : 0 < a / X + d / Y := by positivity
          have hS' : 0 < a / X' + d / Y' := by positivity
          have hCS : (a / X + d / Y) ^ 2 ≤ (a / X' + d / Y') * (a * X' / X ^ 2 + d * Y' / Y ^ 2) := by
            have e : (a / X' + d / Y') * (a * X' / X ^ 2 + d * Y' / Y ^ 2) - (a / X + d / Y) ^ 2 =
                a * d * (X * Y' - Y * X') ^ 2 / (X' * Y' * X ^ 2 * Y ^ 2) := by
              field_simp; ring
            have : 0 ≤ a * d * (X * Y' - Y * X') ^ 2 / (X' * Y' * X ^ 2 * Y ^ 2) := by positivity
            linarith
          calc m * (X + Y * (d / Y ^ 2 * (X ^ 2 / a)))
              ≤ C / (a / X' + d / Y') * (X + Y * (d / Y ^ 2 * (X ^ 2 / a))) :=
                mul_le_mul_of_nonneg_right hm hν.le
            _ = C * (X ^ 2 / a) * ((a / X + d / Y) / (a / X' + d / Y')) := by field_simp
            _ ≤ C * (X ^ 2 / a) * ((a * X' / X ^ 2 + d * Y' / Y ^ 2) / (a / X + d / Y)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              rw [div_le_div_iff₀ hS' hS]; nlinarith [hCS]
            _ = C / (a / X + d / Y) * (X' + Y' * (d / Y ^ 2 * (X ^ 2 / a))) := by field_simp
        · calc m * (X + Y * (d / Y ^ 2 * (X ^ 2 / a))) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hm hν.le
            _ ≤ _ := mul_nonneg (by positivity) (add_nonneg hX' (mul_nonneg hY' (by positivity)))
      have shrink : ∀ C a d X Y z : ℝ, 0 < C → 0 < a → 0 < d → 0 < X → 0 < Y → 0 < z →
          z < C / (a / X + d / Y) → ∃ x', 0 < x' ∧ x' < X ∧ C / (a / x' + d / Y) = z := by
        intro C a d X Y z hC ha hd hX hY hz h
        have := hX.ne'; have := hY.ne'; have := ha.ne'; have := hz.ne'; have := hC.ne'
        have hS : a / X + d / Y < C / z := by
          rw [lt_div_iff₀ hz]; rw [lt_div_iff₀ (by positivity)] at h; linarith
        have hEp : 0 < C / z - d / Y := by
          have : 0 < a / X := by positivity
          linarith
        refine ⟨a / (C / z - d / Y), by positivity, ?_, ?_⟩
        · rw [div_lt_iff₀ hEp]
          have e : a = X * (a / X) := by field_simp
          nlinarith [mul_lt_mul_of_pos_left (show a / X < C / z - d / Y by linarith) hX]
        · have e : a / (a / (C / z - d / Y)) = C / z - d / Y := by field_simp
          rw [e, sub_add_cancel]; field_simp
      have key : ∀ w : Fin k → Fin B → ℝ, (∀ x ∈ favorablePairs P, 0 < w x.1 x.2) →
          ((α ∈ MPBSelect.feasibleSet k B ∧ ∀ α' ∈ MPBSelect.feasibleSet k B,
              (favorablePairs P).inf' (favorablePairs_nonempty P)
                  (fun x => w x.1 x.2 * P.G α' x.1 x.2) ≤
                (favorablePairs P).inf' (favorablePairs_nonempty P)
                  (fun x => w x.1 x.2 * P.G α x.1 x.2)) ↔
            (GlobalBalanceAll P α ∧ ∀ x ∈ favorablePairs P, ∀ x' ∈ favorablePairs P,
              w x.1 x.2 * P.G α x.1 x.2 = w x'.1 x'.2 * P.G α x'.1 x'.2)) := by
        intro w hw
        have hne := favorablePairs_nonempty P
        obtain ⟨hsum, hnn⟩ := hα
        set z := (favorablePairs P).inf' (favorablePairs_nonempty P)
          (fun x => w x.1 x.2 * P.G α x.1 x.2) with hz
        have hzle : ∀ x ∈ favorablePairs P, z ≤ w x.1 x.2 * P.G α x.1 x.2 :=
          fun x hx => Finset.inf'_le _ hx
        have αpos_of : 0 < z → ∀ j b, 0 < α j b := by
          intro hz0 j b
          have hpair : ∀ i, i ≠ P.ib b → 0 < α i b ∧ 0 < α (P.ib b) b := by
            intro i hi
            have hx : (i, b) ∈ favorablePairs P := (memF _).2 hi
            have h1 := lt_of_lt_of_le hz0 (hzle _ hx)
            have h2 : 0 < P.G α i b := pos_of_mul_pos_right h1 (hw _ hx).le
            exact Gpos α i b h2
          by_cases hj : j = P.ib b
          · obtain ⟨i, hi⟩ := exists_ne (P.ib b)
            rw [hj]; exact (hpair i hi).2
          · exact (hpair j hj).1
        constructor
        · rintro ⟨-, hopt⟩
          have hBpos : 0 < B := by
            obtain ⟨x, _⟩ := P.Xi_nonempty
            exact Nat.lt_of_le_of_lt (Nat.zero_le _) x.2.isLt
          have hkpos : 0 < k := by have := P.two_le_k; omega
          have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hkpos
          have hBR : (0 : ℝ) < B := Nat.cast_pos.mpr hBpos
          have hu : (fun (_ : Fin k) (_ : Fin B) => 1 / ((k : ℝ) * B)) ∈ MPBSelect.feasibleSet k B := by
            refine ⟨?_, fun i b => div_pos one_pos (mul_pos hkR hBR) |>.le⟩
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have := hkR.ne'; have := hBR.ne'
            field_simp
          have hz0 : 0 < z := by
            refine lt_of_lt_of_le ?_ (hopt _ hu)
            rw [Finset.lt_inf'_iff]
            rintro ⟨i, b⟩ hx
            have hio : i ≠ P.ib b := (memF _).1 hx
            have hup : (0 : ℝ) < 1 / ((k : ℝ) * B) := div_pos one_pos (mul_pos hkR hBR)
            show 0 < w i b * P.G (fun (_ : Fin k) (_ : Fin B) => 1 / ((k : ℝ) * B)) i b
            rw [fGval w _ i b _ _ rfl rfl hup hup]
            have : 0 < w i b := hw _ hx
            have := dpos i b hio; have := P.lam_pos i b; have := P.lam_pos (P.ib b) b
            positivity
          have noImp : ∀ β : Fin k → Fin B → ℝ, (∀ i b, 0 ≤ β i b) → ∑ i, ∑ b, β i b < 1 →
              (∀ x ∈ favorablePairs P, z ≤ w x.1 x.2 * P.G β x.1 x.2) → False := by
            intro β hβ hβs hβz
            obtain ⟨x0, hx0⟩ := favorablePairs_nonempty P
            have h1 := lt_of_lt_of_le hz0 (hβz x0 hx0)
            have h2 := Gpos β x0.1 x0.2 (pos_of_mul_pos_right h1 (hw _ hx0).le)
            set M := ∑ i, ∑ b, β i b with hM
            have hMpos : 0 < M := by
              have e1 : β x0.1 x0.2 ≤ ∑ b, β x0.1 b :=
                Finset.single_le_sum (fun b _ => hβ x0.1 b) (Finset.mem_univ _)
              have e2 : ∑ b, β x0.1 b ≤ M :=
                Finset.single_le_sum (f := fun i => ∑ b, β i b)
                  (fun i _ => Finset.sum_nonneg fun b _ => hβ i b) (Finset.mem_univ _)
              linarith [h2.1]
            have hβ' : (fun i b => (1 / M) * β i b) ∈ MPBSelect.feasibleSet k B := by
              refine ⟨?_, fun i b => mul_nonneg (by positivity) (hβ i b)⟩
              simp only [← Finset.mul_sum]
              rw [← hM]; field_simp
            have hle := hopt _ hβ'
            have hlt : z < (favorablePairs P).inf' (favorablePairs_nonempty P)
                (fun x => w x.1 x.2 * P.G (fun i b => (1 / M) * β i b) x.1 x.2) := by
              rw [Finset.lt_inf'_iff]
              intro x hx
              have e : w x.1 x.2 * P.G (fun i b => (1 / M) * β i b) x.1 x.2 =
                  (1 / M) * (w x.1 x.2 * P.G β x.1 x.2) := by
                rw [Ghom β (1 / M) (by positivity)]; ring
              rw [e]
              have h3 := hβz x hx
              have h4 : 1 < 1 / M := by rw [lt_div_iff₀ hMpos]; linarith
              nlinarith [mul_lt_mul_of_pos_right h4 hz0,
                mul_le_mul_of_nonneg_left h3 (le_of_lt (lt_trans one_pos h4))]
            exact absurd hle (not_le.mpr hlt)
          have αp := αpos_of hz0
          have hall : ∀ x ∈ favorablePairs P, w x.1 x.2 * P.G α x.1 x.2 = z := by
            rintro ⟨i0, b0⟩ hx0
            by_contra hne'
            have hgt : z < w i0 b0 * P.G α i0 b0 := lt_of_le_of_ne (hzle _ hx0) (Ne.symm hne')
            have hio : i0 ≠ P.ib b0 := (memF _).1 hx0
            have hw0 : 0 < w i0 b0 := hw _ hx0
            rw [fGval w α i0 b0 _ _ rfl rfl (αp _ _) (αp _ _)] at hgt
            have := dpos i0 b0 hio
            obtain ⟨x', hx'p, hx'lt, hx'eq⟩ := shrink _ _ _ _ _ _ (by positivity)
              (by have := P.lam_pos i0 b0; positivity)
              (by have := P.lam_pos (P.ib b0) b0; positivity) (αp _ _) (αp _ _) hz0 hgt
            apply noImp (fun i b => if i = i0 ∧ b = b0 then x' else α i b)
            · intro i b; split_ifs; exact hx'p.le; exact hnn i b
            · rw [← hsum]
              apply Finset.sum_lt_sum
              · intro i _; apply Finset.sum_le_sum; intro b _
                split_ifs with h
                · rw [h.1, h.2]; exact hx'lt.le
                · exact le_rfl
              · refine ⟨i0, Finset.mem_univ _, ?_⟩
                apply Finset.sum_lt_sum
                · intro b _
                  split_ifs with h
                  · rw [h.2]; exact hx'lt.le
                  · exact le_rfl
                · exact ⟨b0, Finset.mem_univ _, by rw [if_pos ⟨rfl, rfl⟩]; exact hx'lt⟩
            · rintro ⟨i, b⟩ hx
              show z ≤ w i b * P.G (fun i b => if i = i0 ∧ b = b0 then x' else α i b) i b
              by_cases hib : i = i0 ∧ b = b0
              · rw [hib.1, hib.2]
                rw [fGval w _ i0 b0 x' (α (P.ib b0) b0) (if_pos ⟨rfl, rfl⟩)
                  (if_neg (fun h => hio h.1.symm)) hx'p (αp _ _), hx'eq]
              · have hob : ¬(P.ib b = i0 ∧ b = b0) := by
                  rintro ⟨h1, h2⟩
                  apply hio; rw [← h2, ← h1]
                rw [Gcongr' _ α i b (if_neg hib) (if_neg hob)]
                exact hzle _ hx
          refine ⟨?_, fun x hx x' hx' => by rw [hall x hx, hall x' hx']⟩
          intro b
          obtain ⟨E, hE⟩ : ∃ E : Fin k → ℝ,
              E = fun i => w i b * (P.y i b - P.y (P.ib b) b) ^ 2 / 2 / z := ⟨_, rfl⟩
          obtain ⟨d, hd⟩ : ∃ d : ℝ, d = P.lam (P.ib b) b ^ 2 := ⟨_, rfl⟩
          have hY0 := αp (P.ib b) b
          have hdp : 0 < d := by rw [hd]; have := P.lam_pos (P.ib b) b; positivity
          set Sb := Finset.univ.filter (fun i : Fin k => i ≠ P.ib b) with hSb
          have hEi : ∀ i ∈ Sb, E i - d * (α (P.ib b) b)⁻¹ = P.lam i b ^ 2 / α i b := by
            intro i hi
            have hio : i ≠ P.ib b := (Finset.mem_filter.1 hi).2
            have hx : (i, b) ∈ favorablePairs P := (memF _).2 hio
            have h : w i b * P.G α i b = z := hall _ hx
            rw [fGval w α i b _ _ rfl rfl (αp _ _) (αp _ _)] at h
            simp only [hE, hd]
            rw [← h]
            have : 0 < w i b := hw _ hx
            have := dpos i b hio
            have := (αp i b).ne'; have := hY0.ne'; have := (P.lam_pos i b).ne'
            have := (P.lam_pos (P.ib b) b).ne'
            have := (sub_pos.mpr (P.ib_spec b i hio)).ne'
            have hS : 0 < P.lam i b ^ 2 / α i b + P.lam (P.ib b) b ^ 2 / α (P.ib b) b := by
              have := αp i b; have := P.lam_pos i b; have := P.lam_pos (P.ib b) b; positivity
            have := hS.ne'
            field_simp
            ring
          have hEpos : ∀ i ∈ Sb, 0 < E i - d * (α (P.ib b) b)⁻¹ := by
            intro i hi; rw [hEi i hi]; have := αp i b; have := P.lam_pos i b; positivity
          have hderiv_i : ∀ y : ℝ, y ≠ 0 → ∀ i,
              HasDerivAt (fun y => E i - d * y⁻¹) (-(d * -(y ^ 2)⁻¹)) y :=
            fun y hy i => ((hasDerivAt_inv hy).const_mul d).const_sub (E i)
          have hT : HasDerivAt (fun y => y + ∑ i ∈ Sb, P.lam i b ^ 2 * (E i - d * y⁻¹)⁻¹)
              (1 + ∑ i ∈ Sb, P.lam i b ^ 2 * (-(-(d * -(α (P.ib b) b ^ 2)⁻¹)) /
                (E i - d * (α (P.ib b) b)⁻¹) ^ 2)) (α (P.ib b) b) := by
            apply (hasDerivAt_id' _).add
            apply HasDerivAt.fun_sum
            intro i hi
            exact ((hderiv_i _ hY0.ne' i).inv (hEpos i hi).ne').const_mul _
          have hloc : IsLocalMin (fun y => y + ∑ i ∈ Sb, P.lam i b ^ 2 * (E i - d * y⁻¹)⁻¹)
              (α (P.ib b) b) := by
            have h1 : ∀ᶠ y in nhds (α (P.ib b) b), 0 < y := eventually_gt_nhds hY0
            have h2 : ∀ᶠ y in nhds (α (P.ib b) b), ∀ i ∈ Sb, 0 < E i - d * y⁻¹ := by
              rw [Filter.eventually_all_finset]
              intro i hi
              exact (hderiv_i _ hY0.ne' i).continuousAt.eventually (lt_mem_nhds (hEpos i hi))
            filter_upwards [h1, h2] with y hy1 hy2
            by_contra hlt
            replace hlt := not_le.mp hlt
            have hlt' : y + ∑ i ∈ Sb, P.lam i b ^ 2 * (E i - d * y⁻¹)⁻¹ <
                α (P.ib b) b + ∑ i ∈ Sb, P.lam i b ^ 2 * (E i - d * (α (P.ib b) b)⁻¹)⁻¹ := hlt
            obtain ⟨β, hβ⟩ : ∃ β : Fin k → Fin B → ℝ, β = fun j b' => if b' = b then
                (if j = P.ib b then y else P.lam j b ^ 2 * (E j - d * y⁻¹)⁻¹) else α j b' :=
              ⟨_, rfl⟩
            have hβo : β (P.ib b) b = y := by rw [hβ]; simp
            have hβb : ∀ j, j ≠ P.ib b → β j b = P.lam j b ^ 2 * (E j - d * y⁻¹)⁻¹ := by
              intro j hj; rw [hβ]; simp [hj]
            have hβother : ∀ j b', b' ≠ b → β j b' = α j b' := by
              intro j b' hb'; rw [hβ]; simp [hb']
            have hcolβ : ∑ j, β j b = y + ∑ i ∈ Sb, P.lam i b ^ 2 * (E i - d * y⁻¹)⁻¹ := by
              rw [colsplit (fun j => β j b) b, hβo]
              congr 1
              apply Finset.sum_congr rfl
              intro j hj; exact hβb j (Finset.mem_filter.1 hj).2
            have hcolα : ∑ j, α j b =
                α (P.ib b) b + ∑ i ∈ Sb, P.lam i b ^ 2 * (E i - d * (α (P.ib b) b)⁻¹)⁻¹ := by
              rw [colsplit (fun j => α j b) b]
              congr 1
              apply Finset.sum_congr rfl
              intro j hj
              rw [hEi j hj]
              have := (αp j b).ne'; have := (P.lam_pos j b).ne'
              field_simp
            apply noImp β
            · intro j b'
              by_cases hb' : b' = b
              · rw [hb']
                by_cases hj : j = P.ib b
                · rw [hj, hβo]; exact hy1.le
                · rw [hβb j hj]
                  have := hy2 j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)
                  have := P.lam_pos j b; positivity
              · rw [hβother j b' hb']; exact hnn j b'
            · have key2 : ∑ b', ∑ j, β j b' < ∑ b', ∑ j, α j b' := by
                apply Finset.sum_lt_sum
                · intro b' _
                  by_cases hb' : b' = b
                  · rw [hb', hcolβ, hcolα]; exact hlt'.le
                  · apply le_of_eq; apply Finset.sum_congr rfl; intro j _; exact hβother j b' hb'
                · exact ⟨b, Finset.mem_univ _, by rw [hcolβ, hcolα]; exact hlt'⟩
              calc ∑ i, ∑ b', β i b' = ∑ b', ∑ i, β i b' := Finset.sum_comm
                _ < ∑ b', ∑ i, α i b' := key2
                _ = ∑ i, ∑ b', α i b' := Finset.sum_comm
                _ = 1 := hsum
            · rintro ⟨i, b'⟩ hx
              show z ≤ w i b' * P.G β i b'
              by_cases hb' : b' = b
              · rw [hb'] at hx ⊢
                have hio : i ≠ P.ib b := (memF _).1 hx
                have hpos : 0 < P.lam i b ^ 2 * (E i - d * y⁻¹)⁻¹ := by
                  have := hy2 i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hio⟩)
                  have := P.lam_pos i b; positivity
                rw [fGval w β i b _ _ (hβb i hio) hβo hpos hy1]
                have hey := (hy2 i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hio⟩)).ne'
                have e1 : P.lam i b ^ 2 / (P.lam i b ^ 2 * (E i - d * y⁻¹)⁻¹) +
                    P.lam (P.ib b) b ^ 2 / y = E i := by
                  rw [← hd]
                  have := (P.lam_pos i b).ne'; have := hy1.ne'
                  field_simp
                  ring
                rw [e1, hE]
                apply le_of_eq
                have : 0 < w i b := hw _ hx
                have := dpos i b hio
                have hC : 0 < w i b * (P.y i b - P.y (P.ib b) b) ^ 2 / 2 := by positivity
                have := hC.ne'; have := hz0.ne'
                have := (sub_pos.mpr (P.ib_spec b i hio)).ne'
                field_simp
              · rw [Gcongr' β α i b' (hβother i b' hb') (hβother _ b' hb')]
                exact hzle _ hx
          have h0 := hloc.hasDerivAt_eq_zero hT
          have hterm : ∀ i ∈ Sb, P.lam i b ^ 2 * (-(-(d * -(α (P.ib b) b ^ 2)⁻¹)) /
                (E i - d * (α (P.ib b) b)⁻¹) ^ 2) =
              -(d / α (P.ib b) b ^ 2) * (α i b ^ 2 / P.lam i b ^ 2) := by
            intro i hi
            rw [hEi i hi]
            have := (αp i b).ne'; have := (P.lam_pos i b).ne'; have := hY0.ne'
            field_simp
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at h0
          rw [← hd]
          have := hY0.ne'; have := hdp.ne'
          field_simp
          field_simp at h0
          linarith
        · rintro ⟨hGB, hPB⟩
          refine ⟨⟨hsum, hnn⟩, ?_⟩
          obtain ⟨x0, hx0, hx0z⟩ := Finset.exists_mem_eq_inf' hne (fun x => w x.1 x.2 * P.G α x.1 x.2)
          have hall : ∀ x ∈ favorablePairs P, w x.1 x.2 * P.G α x.1 x.2 = z := by
            intro x hx; rw [hz, hx0z]; exact hPB x hx x0 hx0
          have hcol0 : ∀ b, α (P.ib b) b = 0 → ∀ i, α i b = 0 := by
            intro b h0 i
            have hGBb := hGB b
            rw [h0] at hGBb
            have hs : ∑ i ∈ Finset.univ.filter (fun i : Fin k => i ≠ P.ib b),
                α i b ^ 2 / P.lam i b ^ 2 = 0 := by
              rw [← hGBb]; simp
            by_cases hi : i = P.ib b
            · rw [hi]; exact h0
            · have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 hs i (by simp [hi])
              have hl := (P.lam_pos i b).ne'
              simpa [hl] using this
          have hz0 : 0 < z := by
            have h1 : ∑ i, ∑ b, α i b ≠ 0 := by rw [hsum]; exact one_ne_zero
            obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
            obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
            have ho : α (P.ib b) b ≠ 0 := fun h => hb (hcol0 b h i)
            have hop : 0 < α (P.ib b) b := lt_of_le_of_ne (hnn _ _) (Ne.symm ho)
            have hs : ∑ i ∈ Finset.univ.filter (fun i : Fin k => i ≠ P.ib b),
                α i b ^ 2 / P.lam i b ^ 2 ≠ 0 := by
              rw [← hGB b]; have := (P.lam_pos (P.ib b) b); positivity
            obtain ⟨j, hj, hj'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
            have hjo : j ≠ P.ib b := (Finset.mem_filter.1 hj).2
            have hjp : 0 < α j b := by
              rcases (hnn j b).lt_or_eq with h | h
              · exact h
              · exfalso; apply hj'; rw [← h]; simp
            have hx : (j, b) ∈ favorablePairs P := (memF _).2 hjo
            rw [← hall _ hx]
            show 0 < w j b * P.G α j b
            rw [fGval w α j b _ _ rfl rfl hjp hop]
            have : 0 < w j b := hw _ hx
            have := dpos j b hjo; have := P.lam_pos j b; have := P.lam_pos (P.ib b) b
            positivity
          have αp := αpos_of hz0
          intro α' hα'
          obtain ⟨hsum', hnn'⟩ := hα'
          set m := (favorablePairs P).inf' (favorablePairs_nonempty P)
            (fun x => w x.1 x.2 * P.G α' x.1 x.2) with hm
          have hml : ∀ x ∈ favorablePairs P, m ≤ w x.1 x.2 * P.G α' x.1 x.2 :=
            fun x hx => Finset.inf'_le _ hx
          have hsumr : ∀ β : Fin k → Fin B → ℝ, ∑ i, ∑ b, β i b = 1 →
              ∑ x ∈ favorablePairs P, (β x.1 x.2 + β (P.ib x.2) x.2 *
                (P.lam (P.ib x.2) x.2 ^ 2 / α (P.ib x.2) x.2 ^ 2 *
                  (α x.1 x.2 ^ 2 / P.lam x.1 x.2 ^ 2))) = 1 := by
            intro β hβ
            refine (sumF (fun i b => β i b + β (P.ib b) b *
                (P.lam (P.ib b) b ^ 2 / α (P.ib b) b ^ 2 * (α i b ^ 2 / P.lam i b ^ 2)))).trans ?_
            rw [Finset.sum_comm] at hβ
            rw [← hβ]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, colsplit (fun i => β i b) b]
            have : ∑ i ∈ Finset.univ.filter (fun i : Fin k => i ≠ P.ib b),
                P.lam (P.ib b) b ^ 2 / α (P.ib b) b ^ 2 * (α i b ^ 2 / P.lam i b ^ 2) = 1 := by
              rw [← Finset.mul_sum, ← hGB b]
              have := (αp (P.ib b) b).ne'; have := (P.lam_pos (P.ib b) b).ne'
              field_simp
            rw [this]; ring
          have hpair : ∀ x ∈ favorablePairs P,
              m * (α x.1 x.2 + α (P.ib x.2) x.2 *
                (P.lam (P.ib x.2) x.2 ^ 2 / α (P.ib x.2) x.2 ^ 2 *
                  (α x.1 x.2 ^ 2 / P.lam x.1 x.2 ^ 2))) ≤
              z * (α' x.1 x.2 + α' (P.ib x.2) x.2 *
                (P.lam (P.ib x.2) x.2 ^ 2 / α (P.ib x.2) x.2 ^ 2 *
                  (α x.1 x.2 ^ 2 / P.lam x.1 x.2 ^ 2))) := by
            rintro ⟨i, b⟩ hx
            have hio : i ≠ P.ib b := (memF _).1 hx
            have h1 : m ≤ w i b * P.G α' i b := hml _ hx
            have h2 : w i b * P.G α i b = z := hall _ hx
            rw [fG] at h1
            rw [fGval w α i b _ _ rfl rfl (αp i b) (αp _ b)] at h2
            rw [← h2]
            have : 0 < w i b := hw _ hx
            have := dpos i b hio
            exact pairIneq (w i b * (P.y i b - P.y (P.ib b) b) ^ 2 / 2) (P.lam i b ^ 2)
              (P.lam (P.ib b) b ^ 2) (α i b) (α (P.ib b) b) (α' i b) (α' (P.ib b) b) m
              (by positivity) (by have := P.lam_pos i b; positivity)
              (by have := P.lam_pos (P.ib b) b; positivity) (αp i b) (αp _ b) (hnn' _ _) (hnn' _ _) h1
          have hs := Finset.sum_le_sum hpair
          rw [← Finset.mul_sum, ← Finset.mul_sum, hsumr α hsum, hsumr α' hsum'] at hs
          simpa using hs
      have hW1 : ∀ i b, 1 ≤ P.W i b := by
        intro i b; unfold MPBSelect.Problem.W; split_ifs <;> exact le_max_right _ _
      have hwAcc : ∀ x ∈ favorablePairs P, 0 < wAcc P x.1 x.2 := by
        intro x _; unfold wAcc; split_ifs
        · exact one_pos
        · linarith [hW1 x.1 x.2]
      have hwFN : ∀ x ∈ favorablePairs P, 0 < wFN P x.1 x.2 := by
        intro x _; unfold wFN; split_ifs
        · linarith [hW1 x.1 x.2]
        · exact one_pos
      exact ⟨key _ hwAcc, key _ hwFN⟩
