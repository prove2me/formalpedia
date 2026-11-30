-- Prove2me | solution 1 for RobustPower.StochGap.Supplement.theorem_2_3_robust_le_rho_delta_stoch
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:12:19.301537+00:00
-- url     : https://prove2.me/submissions/06ab8b44-00cc-41f9-936f-5059aad63c0d

import Mathlib
import Definitions.hex_89.hex_54.Def_RobustPower_StochGap_SymmetricSets
import Definitions.hex_7c.hex_fe.Def_RobustPower_StochGap_Problems

open MeasureTheory Matrix

open RobustPower
open RobustPower.StochGap

/-- Theorem 2.3 (p. 16), corrected: the hypotheses of Theorem 2.2 together with the attained
coordinatewise extrema `bˡ`, `bʰ` of (2.26) and `bˡ ≥ ρ • bʰ` for some `ρ ≥ 0` give
`z_Rob(b) ≤ (2 / (δ (1 + ρ))) · z_Stoch(b)`, provided all right-hand sides are zero,
the first stage is continuous (`I₁ = ∅`), or the scaling factor `2 / (δ (1 + ρ))` is a natural number. -/
theorem solution {m n₁ n₂ : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Matrix (Fin m) (Fin n₁) ℝ) (B : Matrix (Fin m) (Fin n₂) ℝ)
    (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (b : Ω → Fin m → ℝ) (hb : ∀ ω, 0 ≤ b ω) (hbint : Integrable b μ)
    (I₁ : Set (Fin n₁)) (ω₀ : Ω)
    (hsym : RobustPower.StochGap.IsSymmetricAbout (Set.range b) (b ω₀))
    (δ : ℝ) (hδ : 0 < δ) (hδmem : δ • b ω₀ ∈ Set.range b)
    (hmean : δ • b ω₀ ≤ ∫ ω, b ω ∂μ)
    (bl bh : Fin m → ℝ)
    (hbl : ∀ j, IsLeast (Set.range fun ω => b ω j) (bl j))
    (hbh : ∀ j, IsGreatest (Set.range fun ω => b ω j) (bh j))
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hρb : ρ • bh ≤ bl)
    (hscale : (∀ ω, b ω = 0) ∨ I₁ = ∅ ∨ ∃ k : ℕ, 2 / (δ * (1 + ρ)) = (k : ℝ)) :
    RobustPower.StochGap.zRob A B b I₁ ∅ c d ≤
      ((2 / (δ * (1 + ρ)) : ℝ) : EReal) * RobustPower.StochGap.zStoch μ A B b I₁ ∅ c d := by
        classical
        set τ : ℝ := 2 / (δ * (1 + ρ)) with hτdef
        have hτ : 0 < τ := by positivity
        set I : Fin m → ℝ := ∫ ω, b ω ∂μ with hIdef
        -- key bound: every scenario is dominated by τ • E[b]
        have hbound : ∀ ω, b ω ≤ τ • I := by
          intro ω j
          obtain ⟨⟨ωh, hωh⟩, hub⟩ := hbh j
          simp only at hωh
          have hmemh : b ω₀ + (b ωh - b ω₀) ∈ Set.range b := by
            rw [add_sub_cancel]; exact ⟨ωh, rfl⟩
          obtain ⟨ω', hω'⟩ := (hsym.2 (b ωh - b ω₀)).1 hmemh
          have h1 : bl j ≤ b ω' j := (hbl j).2 ⟨ω', rfl⟩
          have h2 : b ω' j = 2 * b ω₀ j - bh j := by
            rw [hω']; simp [← hωh]; ring
          have h3 : ρ * bh j ≤ bl j := by simpa using hρb j
          have h4 : δ * b ω₀ j ≤ I j := by simpa using hmean j
          have h5 : b ω j ≤ bh j := hub ⟨ω, rfl⟩
          show b ω j ≤ τ * I j
          rw [hτdef, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          have h6 : (1 + ρ) * bh j ≤ 2 * b ω₀ j := by linarith
          have h7 := mul_le_mul_of_nonneg_right h5 (le_of_lt (by positivity : (0:ℝ) < δ * (1 + ρ)))
          have h8 := mul_le_mul_of_nonneg_left h6 hδ.le
          nlinarith
        -- value of any stochastic solution is nonnegative
        have hvalnn : ∀ x y, RobustPower.StochGap.StochFeasible μ A B b I₁ ∅ x y →
            0 ≤ c ⬝ᵥ x + ∫ ω, d ⬝ᵥ y ω ∂μ := by
          intro x y hf
          have h1 : 0 ≤ c ⬝ᵥ x := dotProduct_nonneg_of_nonneg hc hf.1.1
          have h2 : 0 ≤ ∫ ω, d ⬝ᵥ y ω ∂μ :=
            integral_nonneg fun ω => dotProduct_nonneg_of_nonneg hd (hf.2.2 ω).1.1
          linarith
        -- each stochastic solution yields a robust one with τ times its value
        have hval : ∀ x y, RobustPower.StochGap.StochFeasible μ A B b I₁ ∅ x y →
            RobustPower.StochGap.zRob A B b I₁ ∅ c d ≤
              ((τ * (c ⬝ᵥ x + ∫ ω, d ⬝ᵥ y ω ∂μ) : ℝ) : EReal) := by
          intro x y hf
          obtain ⟨hx, hyint, hy⟩ := hf
          set ybar : Fin n₂ → ℝ := ∫ ω, y ω ∂μ with hybar
          have hyi : ∀ j, Integrable (fun ω => y ω j) μ := hyint.eval
          have hbi : ∀ j, Integrable (fun ω => b ω j) μ := hbint.eval
          have hdot : ∀ v : Fin n₂ → ℝ, Integrable (fun ω => v ⬝ᵥ y ω) μ ∧
              ∫ ω, v ⬝ᵥ y ω ∂μ = v ⬝ᵥ ybar := by
            intro v
            have hint : ∀ j ∈ (Finset.univ : Finset (Fin n₂)),
                Integrable (fun ω => v j * y ω j) μ := fun j _ => (hyi j).const_mul (v j)
            refine ⟨?_, ?_⟩
            · simp only [dotProduct]
              exact integrable_finsetSum _ hint
            · simp only [dotProduct]
              rw [integral_finsetSum _ hint]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [integral_const_mul, hybar, eval_integral hyi]
          have hybar_nn : 0 ≤ ybar := by
            intro j
            rw [hybar, eval_integral hyi]
            exact integral_nonneg fun ω => (hy ω).1.1 j
          have hcover : I ≤ A *ᵥ x + B *ᵥ ybar := by
            intro i
            have hBi := hdot (fun j => B i j)
            rw [hIdef, eval_integral hbi]
            have : (A *ᵥ x + B *ᵥ ybar) i = ∫ ω, (A *ᵥ x) i + (fun j => B i j) ⬝ᵥ y ω ∂μ := by
              rw [integral_add (integrable_const _) hBi.1, hBi.2, integral_const]
              simp [Matrix.mulVec]
            rw [this]
            refine integral_mono (hbi i) ((integrable_const _).add hBi.1) fun ω => ?_
            have := (hy ω).2 i
            simpa [Matrix.mulVec] using this
          rcases hscale with h0 | hI | ⟨k, hk⟩
          · -- all right-hand sides vanish: (0,0) is robust feasible
            have hfeas : RobustPower.StochGap.RobFeasible A B b I₁ ∅ (0 : Fin n₁ → ℝ) (0 : Fin n₂ → ℝ) := by
              refine ⟨⟨le_refl _, ?_⟩, ⟨le_refl _, by simp⟩, fun ω => by simp [h0 ω]⟩
              intro i _; exact ⟨0, by simp⟩
            have hle : RobustPower.StochGap.zRob A B b I₁ ∅ c d ≤ (((c ⬝ᵥ 0 + d ⬝ᵥ 0) : ℝ) : EReal) :=
              (iInf_le _ (0 : Fin n₁ → ℝ)).trans ((iInf_le _ (0 : Fin n₂ → ℝ)).trans (iInf_le _ hfeas))
            refine hle.trans ?_
            have := hvalnn x y ⟨hx, hyint, hy⟩
            simp only [dotProduct_zero, add_zero]
            exact_mod_cast (mul_nonneg hτ.le this)
          all_goals
            have hfeas : RobustPower.StochGap.RobFeasible A B b I₁ ∅ (τ • x) (τ • ybar) := by
              refine ⟨⟨smul_nonneg hτ.le hx.1, ?_⟩, ⟨smul_nonneg hτ.le hybar_nn, by simp⟩, fun ω => ?_⟩
              · intro i hi
                first
                | (rw [hI] at hi; exact absurd hi (Set.notMem_empty i))
                | (obtain ⟨z, hz⟩ := hx.2 i hi
                   exact ⟨k * z, by simp [hz, hk]⟩)
              · rw [mulVec_smul, mulVec_smul, ← smul_add]
                exact (hbound ω).trans (smul_le_smul_of_nonneg_left hcover hτ.le)
            have hle : RobustPower.StochGap.zRob A B b I₁ ∅ c d ≤
                (((c ⬝ᵥ (τ • x) + d ⬝ᵥ (τ • ybar)) : ℝ) : EReal) := (iInf_le _ (τ • x)).trans ((iInf_le _ (τ • ybar)).trans (iInf_le _ hfeas))
            refine hle.trans (le_of_eq ?_)
            congr 1
            rw [dotProduct_smul, dotProduct_smul, (hdot d).2]
            simp [smul_eq_mul]; ring
        set S := RobustPower.StochGap.zStoch μ A B b I₁ ∅ c d with hSdef
        rcases eq_or_ne S ⊤ with htop | htop
        · rw [htop, EReal.coe_mul_top_of_pos hτ]; exact le_top
        have hnn : (0 : EReal) ≤ S := by
          rw [hSdef]
          exact le_iInf fun x => le_iInf fun y => le_iInf fun hf => by exact_mod_cast hvalnn x y hf
        have hbot : S ≠ ⊥ := fun h => by rw [h] at hnn; simp at hnn
        have hs : ((S.toReal : ℝ) : EReal) = S := EReal.coe_toReal htop hbot
        have key : ∀ r : ℝ, S.toReal < r →
            RobustPower.StochGap.zRob A B b I₁ ∅ c d ≤ ((τ * r : ℝ) : EReal) := by
          intro r hr
          have hlt : S < (r : EReal) := by rw [← hs]; exact_mod_cast hr
          rw [hSdef] at hlt
          simp only [RobustPower.StochGap.zStoch, iInf_lt_iff] at hlt
          obtain ⟨x, y, hf, hxy⟩ := hlt
          have hxy' : c ⬝ᵥ x + ∫ ω, d ⬝ᵥ y ω ∂μ < r := by exact_mod_cast hxy
          refine (hval x y hf).trans ?_
          exact_mod_cast (mul_le_mul_of_nonneg_left hxy'.le hτ.le)
        rw [← hs, ← EReal.coe_mul]
        refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
        obtain ⟨r', h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 ha
        have h1' : τ * S.toReal < r' := by exact_mod_cast h1
        have h3 : S.toReal < r' / τ := by rw [lt_div_iff₀ hτ]; linarith
        refine (key _ h3).trans (le_trans (le_of_eq ?_) h2.le)
        congr 1
        field_simp
