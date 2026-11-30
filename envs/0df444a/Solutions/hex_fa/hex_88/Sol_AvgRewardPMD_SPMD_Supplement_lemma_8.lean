-- Prove2me | solution 1 for AvgRewardPMD.SPMD.Supplement.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:22:06.365602+00:00
-- url     : https://prove2.me/submissions/3861a390-ab01-4ba2-8a81-c3a17686408e

import Mathlib
import Definitions.hex_72.hex_e1.Def_AvgRewardPMD_SPMD_Setting
import Definitions.hex_f8.hex_48.Def_AvgRewardPMD_SPMD_Supplement_Actor
import Definitions.hex_90.hex_af.Def_AvgRewardPMD_SPMD_Supplement_VRTD

open AvgRewardPMD
open AvgRewardPMD.SPMD
open AvgRewardPMD.SPMD.Supplement

open FoundationsML.ReinforcementLearning Matrix

theorem solution {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (hmix : IsMixing P)
    (herg : IsErgodic P)
    (π : S → A → ℝ) (hπ : IsPolicy π) (hπpos : ∀ s a, 0 < π s a)
    (ν : S → ℝ) (hν : MarkovMixing.IsStationary (stateMatrix P π) ν)
    (c : S → A → ℝ) (d : ℕ) (hd : 0 < d) (Ψ : Matrix (S × A) (Fin d) ℝ)
    (hlin : LinearIndependent ℝ Ψᵀ) (hfeat : ∀ x, ∑ i, Ψ x i ^ 2 ≤ 1)
    (hone : ∀ θ : Fin d → ℝ, Ψ *ᵥ θ ≠ fun _ => 1) :
    0 < dirichletGap P π ν Ψ ∧
      ∀ (θ θ' : Fin d → ℝ) (ρ : ℝ),
        dirichletGap P π ν Ψ * dNormSq ν π (Ψ *ᵥ θ - Ψ *ᵥ θ')
          ≤ (opG P π ν c Ψ θ ρ - opG P π ν c Ψ θ' ρ) ⬝ᵥ (θ - θ') := by
            classical
            let K := stateMatrix P π
            let Q := saTransition P π
            let w := saWeight ν π
            have hK : ∀ s t, 0 ≤ K s t := by
              intro s t
              exact Finset.sum_nonneg fun a _ => mul_nonneg ((hπ s).1 a) ((hP s a).1 t)
            have hKpow : ∀ n : ℕ, (∀ s t, 0 ≤ (K ^ n) s t) ∧ ν ᵥ* K ^ n = ν := by
              intro n
              induction n with
              | zero =>
                constructor
                · intro s t; simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
                · simp
              | succ n ih =>
                constructor
                · intro s t
                  rw [pow_succ, Matrix.mul_apply]
                  exact Finset.sum_nonneg fun u _ => mul_nonneg (ih.1 s u) (hK u t)
                · rw [pow_succ, ← Matrix.vecMul_vecMul, ih.2]
                  exact hν.2
            obtain ⟨s₀, hs₀⟩ : ∃ s, 0 < ν s := by
              have : 0 < ∑ s, ν s := by rw [hν.1.2]; norm_num
              exact (Finset.sum_pos_iff_of_nonneg (fun s _ => hν.1.1 s)).mp this |>.imp fun s hs => hs.2
            have hνpos : ∀ s, 0 < ν s := by
              intro s
              obtain ⟨n, hn⟩ := (herg π hπ).1 s₀ s
              have heq : ∑ t, ν t * (K ^ n) t s = ν s := congrFun (hKpow n).2 s
              have hle := Finset.single_le_sum (fun t _ => mul_nonneg (hν.1.1 t) ((hKpow n).1 t s)) (Finset.mem_univ s₀)
              exact lt_of_lt_of_le (mul_pos hs₀ hn) (heq ▸ hle)
            obtain ⟨a₀, ha₀⟩ : ∃ a, 0 < π s₀ a := by
              have : 0 < ∑ a, π s₀ a := by rw [(hπ s₀).2]; norm_num
              exact (Finset.sum_pos_iff_of_nonneg (fun a _ => (hπ s₀).1 a)).mp this |>.imp fun a ha => ha.2
            have hw : ∀ x, 0 < w x := fun x => mul_pos (hνpos x.1) (hπpos x.1 x.2)
            have hQ : ∀ x y, 0 ≤ Q x y := fun x y => mul_nonneg ((hP x.1 x.2).1 y.1) ((hπ y.1).1 y.2)
            have hQrow : ∀ x, ∑ y, Q x y = 1 := by
              intro x
              simp only [Q, saTransition, Matrix.of_apply, Fintype.sum_prod_type, ← Finset.mul_sum]
              simp only [(hπ _).2, mul_one]
              exact (hP x.1 x.2).2
            have hwstat : ∀ y, ∑ x, w x * Q x y = w y := by
              intro y
              have hs : ∑ s, ν s * ∑ a, π s a * P s a y.1 = ν y.1 := congrFun hν.2 y.1
              simp only [w, Q, saWeight, saTransition, Matrix.of_apply, Fintype.sum_prod_type]
              calc
                _ = (∑ s, ν s * ∑ a, π s a * P s a y.1) * π y.1 y.2 := by
                  simp only [Finset.sum_mul, Finset.mul_sum]
                  congr 1
                  ext s
                  congr 1
                  ext a
                  ring
                _ = _ := by rw [hs]
            have henergy : ∀ x : S × A → ℝ,
                2 * dirichletForm P π ν x = ∑ i, ∑ j, w i * Q i j * (x i - x j)^2 := by
              intro x
              have hr : ∑ i, ∑ j, w i * Q i j * x i ^ 2 = ∑ i, w i * x i ^ 2 := by
                apply Finset.sum_congr rfl
                intro i hi
                calc
                  _ = w i * x i ^ 2 * ∑ j, Q i j := by rw [Finset.mul_sum]; congr 1; ext j; ring
                  _ = _ := by rw [hQrow, mul_one]
              have hc : ∑ i, ∑ j, w i * Q i j * x j ^ 2 = ∑ j, w j * x j ^ 2 := by
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl
                intro j hj
                rw [← Finset.sum_mul, hwstat]
              have hm : dirichletForm P π ν x = (∑ i, w i * x i ^ 2) - ∑ i, ∑ j, w i * Q i j * x i * x j := by
                simp only [dirichletForm, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
                congr 1
                · apply Finset.sum_congr rfl; intro i hi; dsimp [w]; ring
                · apply Finset.sum_congr rfl; intro i hi
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl; intro j hj; dsimp [w, Q]; ring
              calc
                _ = (∑ i, ∑ j, w i * Q i j * x i ^ 2) + (∑ i, ∑ j, w i * Q i j * x j ^ 2) - 2 * ∑ i, ∑ j, w i * Q i j * x i * x j := by rw [hr, hc, hm]; ring
                _ = _ := by
                  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
                  apply Finset.sum_congr rfl; intro i hi
                  apply Finset.sum_congr rfl; intro j hj; ring
            have henergy_nonneg : ∀ x, 0 ≤ dirichletForm P π ν x := by
              intro x
              have : 0 ≤ ∑ i, ∑ j, w i * Q i j * (x i - x j)^2 :=
                Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hw i).le (hQ i j)) (sq_nonneg _)
              linarith [henergy x]
            have hconstant : ∀ x : S × A → ℝ, dirichletForm P π ν x = 0 →
                ∀ i j, x i = x j := by
              intro x hx
              have he : ∀ i j, 0 < Q i j → x i = x j := by
                intro i j hij
                have hz : ∑ i, ∑ j, w i * Q i j * (x i - x j)^2 = 0 := by rw [← henergy, hx]; ring
                have hz' := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
                  Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hw i).le (hQ i j)) (sq_nonneg _))).mp hz i (Finset.mem_univ i)
                have hz'' := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
                  mul_nonneg (mul_nonneg (hw i).le (hQ i j)) (sq_nonneg _))).mp hz' j (Finset.mem_univ j)
                have : (x i - x j)^2 = 0 := (mul_eq_zero.mp hz'').resolve_left (ne_of_gt (mul_pos (hw i) hij))
                nlinarith
              have ha : ∀ s a b, x (s,a) = x (s,b) := by
                intro s a b
                have hp : 0 < ∑ i, w i * Q i (s,a) := by rw [hwstat]; exact hw _
                obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => mul_nonneg (hw i).le (hQ i (s,a)))).mp hp
                have hi' : 0 < Q i (s,a) := (mul_pos_iff_of_pos_left (hw i)).mp hi
                have hpa : 0 < P i.1 i.2 s := (mul_pos_iff_of_pos_right (hπpos s a)).mp hi'
                exact (he i (s,a) hi').symm.trans (he i (s,b) (mul_pos hpa (hπpos s b)))
              have hstep : ∀ s t, 0 < K s t → x (s,a₀) = x (t,a₀) := by
                intro s t hst
                obtain ⟨a, _, ha'⟩ := (Finset.sum_pos_iff_of_nonneg (fun a _ => mul_nonneg ((hπ s).1 a) ((hP s a).1 t))).mp hst
                have hpa : 0 < P s a t := (mul_pos_iff_of_pos_left (hπpos s a)).mp ha'
                exact (ha s a₀ a).trans (he (s,a) (t,a₀) (mul_pos hpa (hπpos t a₀)))
              have hpath : ∀ n s t, 0 < (K^n) s t → x (s,a₀) = x (t,a₀) := by
                intro n
                induction n with
                | zero =>
                  intro s t hst
                  by_cases h : s = t
                  · subst t; rfl
                  · simp [Matrix.one_apply, h] at hst
                | succ n ih =>
                  intro s t hst
                  rw [pow_succ, Matrix.mul_apply] at hst
                  obtain ⟨u, _, hu⟩ := (Finset.sum_pos_iff_of_nonneg (fun u _ => mul_nonneg ((hKpow n).1 s u) (hK u t))).mp hst
                  have hsu : 0 < (K^n) s u := (mul_pos_iff.mp hu).resolve_right (by intro hh; linarith [(hKpow n).1 s u]) |>.1
                  have hut : 0 < K u t := (mul_pos_iff.mp hu).resolve_right (by intro hh; linarith [hK u t]) |>.2
                  exact (ih s u hsu).trans (hstep u t hut)
              intro i j
              obtain ⟨n, hn⟩ := (herg π hπ).1 i.1 j.1
              exact (ha i.1 i.2 a₀).trans ((hpath n i.1 j.1 hn).trans (ha j.1 a₀ j.2))
            have hNpos : ∀ x : S × A → ℝ, x ≠ 0 → 0 < dNormSq ν π x := by
              intro x hx
              obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by simpa only [ne_eq, funext_iff, Pi.zero_apply, not_forall] using hx
              apply lt_of_lt_of_le (mul_pos (hw i) (sq_pos_of_ne_zero hi))
              exact Finset.single_le_sum (fun j _ => mul_nonneg (hw j).le (sq_nonneg _)) (Finset.mem_univ i)
            have hNnonneg : ∀ x : S × A → ℝ, 0 ≤ dNormSq ν π x := fun x =>
              Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (sq_nonneg _)
            have hFpos : ∀ θ : Fin d → ℝ, Ψ *ᵥ θ ≠ 0 → 0 < dirichletForm P π ν (Ψ *ᵥ θ) := by
              intro θ hx
              apply lt_of_le_of_ne (henergy_nonneg _) ?_
              intro hz
              have he := hconstant (Ψ *ᵥ θ) hz.symm
              let k := (Ψ *ᵥ θ) (s₀,a₀)
              have hk : k ≠ 0 := by
                intro hk
                apply hx
                funext i
                exact (he i (s₀,a₀)).trans hk
              apply hone (k⁻¹ • θ)
              rw [Matrix.mulVec_smul]
              funext i
              simp only [Pi.smul_apply, smul_eq_mul]
              rw [he i (s₀,a₀)]
              exact inv_mul_cancel₀ hk
            have hNsmul : ∀ (r : ℝ) (x : S × A → ℝ),
                dNormSq ν π (r • x) = r^2 * dNormSq ν π x := by
              intro r x
              simp only [dNormSq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i hi
              ring
            have hFsmul : ∀ (r : ℝ) (x : S × A → ℝ),
                dirichletForm P π ν (r • x) = r^2 * dirichletForm P π ν x := by
              intro r x
              simp only [dirichletForm, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i hi
              ring
            have hnormalize : ∀ x : S × A → ℝ, 0 < dNormSq ν π x →
                dNormSq ν π ((Real.sqrt (dNormSq ν π x))⁻¹ • x) = 1 := by
              intro x hx
              rw [hNsmul, inv_pow, Real.sq_sqrt hx.le, inv_mul_cancel₀ hx.ne']
            have hinj : Function.Injective Ψ.mulVec := Matrix.mulVec_injective_iff.mpr hlin
            have hcol : Ψ *ᵥ (Pi.single (⟨0, hd⟩ : Fin d) 1) ≠ 0 := by
              intro h
              have hh := hinj (h.trans (Matrix.mulVec_zero Ψ).symm)
              have hh' := congrFun hh (⟨0,hd⟩ : Fin d)
              simp at hh'
            let U : Set (S × A → ℝ) := {x | x ∈ LinearMap.range Ψ.mulVecLin ∧ dNormSq ν π x = 1}
            have hUne : U.Nonempty := by
              let θ : Fin d → ℝ := Pi.single ⟨0,hd⟩ 1
              let r := (Real.sqrt (dNormSq ν π (Ψ *ᵥ θ)))⁻¹
              refine ⟨Ψ *ᵥ (r • θ), ?_⟩
              constructor
              · exact ⟨r • θ, rfl⟩
              · rw [Matrix.mulVec_smul]
                exact hnormalize _ (hNpos _ hcol)
            have hNcont : Continuous (dNormSq ν π) := by
              unfold dNormSq
              fun_prop
            have hFcont : Continuous (dirichletForm P π ν) := by
              unfold dirichletForm Matrix.mulVec dotProduct
              fun_prop
            have hUclosed : IsClosed U :=
              (LinearMap.range Ψ.mulVecLin).closed_of_finiteDimensional.inter (isClosed_eq hNcont continuous_const)
            have hUcompact : IsCompact U := by
              apply (isCompact_Icc : IsCompact (Set.Icc (fun i => -(w i)⁻¹ - 1) (fun i => (w i)⁻¹ + 1))).of_isClosed_subset hUclosed
              intro x hx
              constructor <;> intro i
              all_goals
                have hi : w i * x i ^ 2 ≤ 1 := by
                  rw [← hx.2]
                  exact Finset.single_le_sum (fun j _ => mul_nonneg (hw j).le (sq_nonneg _)) (Finset.mem_univ i)
                have hs : x i ^ 2 ≤ (w i)⁻¹ := by
                  rw [← one_div]
                  apply (le_div_iff₀ (hw i)).mpr
                  nlinarith
                have hw' : 0 < (w i)⁻¹ := inv_pos.mpr (hw i)
                nlinarith [sq_nonneg (x i - 1), sq_nonneg (x i + 1)]
            obtain ⟨xₘ, hxₘ, hmin⟩ := hUcompact.exists_isMinOn hUne hFcont.continuousOn
            have hminpos : 0 < dirichletForm P π ν xₘ := by
              obtain ⟨θ, hθ⟩ := hxₘ.1
              have hxne : xₘ ≠ 0 := by
                intro hz
                have hh := hxₘ.2
                simp [hz, dNormSq] at hh
              rw [← hθ] at hxne ⊢
              exact hFpos θ hxne
            let R : Set ℝ := {r | ∃ θ : Fin d → ℝ, dNormSq ν π (Ψ *ᵥ θ) = 1 ∧ r = dirichletForm P π ν (Ψ *ᵥ θ)}
            have hRne : R.Nonempty := by
              obtain ⟨x, hx⟩ := hUne
              obtain ⟨θ, rfl⟩ := hx.1
              exact ⟨_, θ, hx.2, rfl⟩
            have hRbdd : BddBelow R := ⟨0, by rintro r ⟨θ, hθ, rfl⟩; exact henergy_nonneg _⟩
            have hgap : 0 < dirichletGap P π ν Ψ := by
              apply lt_of_lt_of_le hminpos
              apply le_csInf hRne
              rintro r ⟨θ, hθ, rfl⟩
              exact hmin ⟨⟨θ, rfl⟩, hθ⟩
            have hgap_le : ∀ θ : Fin d → ℝ,
                dirichletGap P π ν Ψ * dNormSq ν π (Ψ *ᵥ θ) ≤ dirichletForm P π ν (Ψ *ᵥ θ) := by
              intro θ
              by_cases hx : Ψ *ᵥ θ = 0
              · simp [hx, dNormSq, dirichletForm]
              have hn := hNpos _ hx
              let r := (Real.sqrt (dNormSq ν π (Ψ *ᵥ θ)))⁻¹
              have hnormalized := hnormalize _ hn
              have hg : dirichletGap P π ν Ψ ≤ dirichletForm P π ν (Ψ *ᵥ (r • θ)) :=
                csInf_le hRbdd ⟨r • θ, by rw [Matrix.mulVec_smul]; exact hnormalized, rfl⟩
              rw [Matrix.mulVec_smul, hFsmul] at hg
              have hr : r^2 = (dNormSq ν π (Ψ *ᵥ θ))⁻¹ := by
                dsimp [r]
                rw [inv_pow, Real.sq_sqrt hn.le]
              rw [hr] at hg
              have hg' := mul_le_mul_of_nonneg_right hg hn.le
              calc
                _ ≤ (dNormSq ν π (Ψ *ᵥ θ))⁻¹ * dirichletForm P π ν (Ψ *ᵥ θ) * dNormSq ν π (Ψ *ᵥ θ) := hg'
                _ = _ := by rw [mul_right_comm, inv_mul_cancel₀ hn.ne', one_mul]
            have hop : ∀ (θ θ' : Fin d → ℝ) (ρ : ℝ),
                (opG P π ν c Ψ θ ρ - opG P π ν c Ψ θ' ρ) ⬝ᵥ (θ - θ') =
                  dirichletForm P π ν (Ψ *ᵥ (θ - θ')) := by
              intro θ θ' ρ
              unfold opG
              rw [← Matrix.mulVec_sub, dotProduct_comm, Matrix.dotProduct_transpose_mulVec]
              simp only [dotProduct, dirichletForm, Matrix.mulVec_sub, Pi.sub_apply]
              apply Finset.sum_congr rfl
              intro i hi
              ring
            refine ⟨hgap, ?_⟩
            intro θ θ' ρ
            rw [hop, ← Matrix.mulVec_sub]
            exact hgap_le (θ - θ')
