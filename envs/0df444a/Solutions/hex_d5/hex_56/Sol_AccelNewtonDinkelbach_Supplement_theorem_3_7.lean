-- Prove2me | solution 1 for AccelNewtonDinkelbach.Supplement.theorem_3_7
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:46:53.566764+00:00
-- url     : https://prove2.me/submissions/8437ab82-699a-45f9-9322-38b1530f0d27

import Mathlib
import Definitions.hex_0b.hex_22.Def_AccelNewtonDinkelbach_Supplement_LinearFractionalProgram

open AccelNewtonDinkelbach
open AccelNewtonDinkelbach.Supplement

open LinearFractionalProgram

set_option autoImplicit false

/-- **Theorem 3.7 (linear fractional programming unboundedness).**
Dadush, Koh, Natura, Végh, arXiv:2004.08634v4, Theorem 3.7, pp.9–10.

For a polyhedron `D` with at least one point of positive denominator, `(F)` has value `−∞`
iff either a point of `D`, or a recession direction of all of `D`, has negative numerator and
zero denominator.  The value is extended-real, so unboundedness is literally equality to `⊥`. -/
theorem solution {m : ℕ} (P : LinearFractionalProgram m) (hpoly : P.IsPolyhedron)
    (hfeas : ∃ x, P.Feasible x) :
    P.value = ⊥ ↔
      (∃ x ∈ P.D, dot P.c x < 0 ∧ dot P.d x = 0) ∨
      (∃ r, dot P.c r < 0 ∧ dot P.d r = 0 ∧ P.IsRecessionDirection r) := by
        have farkas : ∀ (n : ℕ) (a : Fin n → ((Fin m → ℝ) × ℝ) →ₗ[ℝ] ℝ)
            (f : ((Fin m → ℝ) × ℝ) →ₗ[ℝ] ℝ), (∀ v, (∀ i, 0 ≤ a i v) → 0 ≤ f v) →
            ∃ l : Fin n → ℝ, (∀ i, 0 ≤ l i) ∧ ∀ v, f v = ∑ i, l i * a i v := by
          intro n
          induction n with
          | zero =>
            intro a f hf
            refine ⟨fun _ => 0, by simp, fun v => ?_⟩
            have h1 := hf v (fun i => Fin.elim0 i)
            have h2 := hf (-v) (fun i => Fin.elim0 i)
            simp only [map_neg] at h2
            simp
            linarith
          | succ n ih =>
            intro a f hf
            by_cases hc : ∀ v, (∀ i : Fin n, 0 ≤ a i.castSucc v) → 0 ≤ f v
            · obtain ⟨l, hl0, hl⟩ := ih (fun i => a i.castSucc) f hc
              refine ⟨Fin.snoc l 0, ?_, ?_⟩
              · intro i
                refine Fin.lastCases ?_ (fun j => ?_) i
                · simp
                · simp [hl0 j]
              · intro v
                rw [Fin.sum_univ_castSucc]
                simp [hl v]
            · push Not at hc
              obtain ⟨w, hw, hfw⟩ := hc
              have hhw : a (Fin.last n) w < 0 := by
                by_contra hh
                push Not at hh
                have := hf w (fun i => Fin.lastCases hh (fun j => hw j) i)
                linarith
              set h := a (Fin.last n) with hh_def
              let a' : Fin n → ((Fin m → ℝ) × ℝ) →ₗ[ℝ] ℝ :=
                fun i => a i.castSucc - (a i.castSucc w / h w) • h
              let f' : ((Fin m → ℝ) × ℝ) →ₗ[ℝ] ℝ := f - (f w / h w) • h
              have hf' : ∀ v, (∀ i, 0 ≤ a' i v) → 0 ≤ f' v := by
                intro v hv
                have e : f' v = f (v - (h v / h w) • w) := by
                  simp only [f', LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul,
                    smul_eq_mul]
                  ring
                rw [e]
                apply hf
                intro i
                refine Fin.lastCases ?_ (fun j => ?_) i
                · rw [← hh_def]
                  simp only [map_sub, map_smul, smul_eq_mul]
                  rw [div_mul_cancel₀ _ hhw.ne]
                  simp
                · have := hv j
                  simp only [a', LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at this
                  simp only [map_sub, map_smul, smul_eq_mul]
                  have : a j.castSucc w / h w * h v = h v / h w * a j.castSucc w := by ring
                  linarith
              obtain ⟨l, hl0, hl⟩ := ih a' f' hf'
              refine ⟨Fin.snoc l ((f w - ∑ i, l i * a i.castSucc w) / h w), ?_, ?_⟩
              · intro i
                refine Fin.lastCases ?_ (fun j => ?_) i
                · simp only [Fin.snoc_last]
                  apply div_nonneg_of_nonpos _ hhw.le
                  have : 0 ≤ ∑ i, l i * a i.castSucc w :=
                    Finset.sum_nonneg (fun i _ => mul_nonneg (hl0 i) (hw i))
                  linarith
                · simp [hl0 j]
              · intro v
                have := hl v
                simp only [a', f', LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, mul_sub,
                  Finset.sum_sub_distrib] at this
                rw [Fin.sum_univ_castSucc]
                simp only [Fin.snoc_castSucc, Fin.snoc_last]
                have e : ∑ i, l i * (a i.castSucc w / h w * h v)
                    = (∑ i, l i * a i.castSucc w) * (h v / h w) := by
                  rw [Finset.sum_mul]
                  exact Finset.sum_congr rfl (fun i _ => by ring)
                rw [e] at this
                have e2 : (f w - ∑ i, l i * a i.castSucc w) / h w * h v
                    = f w / h w * h v - (∑ i, l i * a i.castSucc w) * (h v / h w) := by ring
                rw [← hh_def, e2]
                linarith
        obtain ⟨q, A, b, hD⟩ := hpoly
        obtain ⟨x0, hx0D, hx0d⟩ := hfeas
        have dot_comb : ∀ (a x y : Fin m → ℝ) (α β : ℝ),
            dot a (fun i => α * x i + β * y i) = α * dot a x + β * dot a y := by
          intro a x y α β
          simp only [dot]
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun i _ => by ring)
        have memD : ∀ x, x ∈ P.D ↔ ∀ i, b i ≤ dot (A i) x := by
          intro x; rw [hD]; rfl
        have unb : ∀ γ : ℝ, γ < 0 → (∀ s : ℝ, 0 ≤ s → ∃ x, P.Feasible x ∧
            dot P.c x / dot P.d x = (dot P.c x0 + s * γ) / dot P.d x0) → P.value = ⊥ := by
          intro γ hγ H
          rw [EReal.eq_bot_iff_forall_lt]
          intro M
          set K := |dot P.c x0 - M * dot P.d x0| + 1 with hK
          have hKpos : 0 < K := by positivity
          obtain ⟨x, hx, hxr⟩ := H (K / (-γ)) (div_nonneg hKpos.le (by linarith))
          have hlt : dot P.c x / dot P.d x < M := by
            rw [hxr, div_lt_iff₀ hx0d]
            have e : K / (-γ) * γ = -K := by
              rw [div_mul_eq_mul_div, div_eq_iff (by linarith : -γ ≠ 0)]; ring
            have := le_abs_self (dot P.c x0 - M * dot P.d x0)
            rw [e]
            linarith
          calc P.value ≤ ((dot P.c x / dot P.d x : ℝ) : EReal) := sInf_le ⟨x, hx, rfl⟩
            _ < M := by exact_mod_cast hlt
        constructor
        · intro hv
          by_contra hneg
          rw [not_or] at hneg
          obtain ⟨h1, h2⟩ := hneg
          have mkL : ∀ (a : Fin m → ℝ) (β : ℝ), ∃ L : ((Fin m → ℝ) × ℝ) →ₗ[ℝ] ℝ,
              ∀ y s, L (y, s) = dot a y + β * s := by
            intro a β
            refine ⟨{ toFun := fun v => dot a v.1 + β * v.2, map_add' := ?_, map_smul' := ?_ },
              fun y s => rfl⟩
            · intro u v
              simp only [Prod.fst_add, Prod.snd_add, dot, Pi.add_apply, mul_add,
                Finset.sum_add_distrib]
              ring
            · intro r u
              simp only [Prod.smul_fst, Prod.smul_snd, dot, Pi.smul_apply, smul_eq_mul,
                RingHom.id_apply]
              rw [mul_add, Finset.mul_sum]
              congr 1
              · exact Finset.sum_congr rfl (fun i _ => by ring)
              · ring
          choose LA hLA using fun i => mkL (A i) (-b i)
          obtain ⟨Ls, hLs⟩ := mkL 0 1
          obtain ⟨Ld, hLd⟩ := mkL P.d 0
          obtain ⟨Lnd, hLnd⟩ := mkL (-P.d) 0
          obtain ⟨Lc, hLc⟩ := mkL P.c 0
          have dneg : ∀ y, dot (-P.d) y = - dot P.d y := by
            intro y; simp [dot]
          have dzero : ∀ y, dot (0 : Fin m → ℝ) y = 0 := by
            intro y; simp [dot]
          let fam : Fin (q+3) → ((Fin m → ℝ) × ℝ) →ₗ[ℝ] ℝ :=
            Fin.cons Ls (Fin.cons Ld (Fin.cons Lnd LA))
          have hyp : ∀ v, (∀ i, 0 ≤ fam i v) → 0 ≤ Lc v := by
            rintro ⟨y, s⟩ hv
            have hs := hv 0
            have hd1 := hv ((0 : Fin (q+2)).succ)
            have hd2 := hv ((0 : Fin (q+1)).succ.succ)
            have hA : ∀ i, 0 ≤ LA i (y, s) := fun i => hv i.succ.succ.succ
            simp only [fam, Fin.cons_zero, Fin.cons_succ] at hs hd1 hd2
            rw [hLs, dzero] at hs
            rw [hLd] at hd1
            rw [hLnd, dneg] at hd2
            simp only [hLA] at hA
            rw [hLc]
            have hdy : dot P.d y = 0 := by linarith
            rcases lt_or_eq_of_le (show (0:ℝ) ≤ s by linarith) with hsp | hs0
            · have hxD : (fun i => s⁻¹ * y i + 0 * y i) ∈ P.D := by
                rw [memD]
                intro i
                rw [dot_comb]
                have := hA i
                rw [← sub_nonneg]
                have e : s⁻¹ * dot (A i) y + 0 * dot (A i) y - b i = s⁻¹ * (dot (A i) y + -b i * s) := by
                  field_simp; ring
                rw [e]; positivity
              have hxd : dot P.d (fun i => s⁻¹ * y i + 0 * y i) = 0 := by
                rw [dot_comb, hdy]; ring
              have hxc : 0 ≤ dot P.c (fun i => s⁻¹ * y i + 0 * y i) := by
                by_contra hc
                push Not at hc
                exact h1 ⟨_, hxD, hc, hxd⟩
              rw [dot_comb] at hxc
              have : 0 ≤ s * (s⁻¹ * dot P.c y + 0 * dot P.c y) := mul_nonneg hsp.le hxc
              have e : s * (s⁻¹ * dot P.c y + 0 * dot P.c y) = dot P.c y := by field_simp; ring
              rw [e] at this; linarith
            · subst hs0
              by_contra hc
              push Not at hc
              apply h2
              refine ⟨y, by linarith, hdy, ?_⟩
              intro x hx t ht
              rw [memD] at hx ⊢
              intro i
              have := hA i
              have e := dot_comb (A i) x y 1 t
              simp only [one_mul] at e
              rw [e]
              have := hx i
              have : 0 ≤ t * dot (A i) y := mul_nonneg ht (by linarith)
              linarith
          obtain ⟨l, hl0, hl⟩ := farkas (q+3) fam Lc hyp
          have bound : ∀ x, P.Feasible x → l ((0 : Fin (q+2)).succ) - l ((0 : Fin (q+1)).succ.succ)
              ≤ dot P.c x / dot P.d x := by
            intro x hx
            obtain ⟨hxD, hxd⟩ := hx
            have e := hl (x, 1)
            rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ] at e
            simp only [fam, Fin.cons_zero, Fin.cons_succ, hLc, hLs, hLd, hLnd, hLA, dzero, dneg] at e
            have hsum : 0 ≤ ∑ i : Fin q, l i.succ.succ.succ * (dot (A i) x + -b i * 1) := by
              apply Finset.sum_nonneg
              intro i _
              apply mul_nonneg (hl0 _)
              have := (memD x).1 hxD i
              linarith
            have h0 := hl0 0
            have h1' := hl0 ((0 : Fin (q+2)).succ)
            have h2' := hl0 ((0 : Fin (q+1)).succ.succ)
            rw [le_div_iff₀ hxd]
            nlinarith
          have : ((l ((0 : Fin (q+2)).succ) - l ((0 : Fin (q+1)).succ.succ) : ℝ) : EReal) ≤ P.value := by
            apply le_sInf
            rintro z ⟨x, hx, rfl⟩
            exact_mod_cast bound x hx
          rw [hv] at this
          exact absurd (le_bot_iff.mp this) (EReal.coe_ne_bot _)
        · rintro (⟨x1, hx1D, hx1c, hx1d⟩ | ⟨r, hrc, hrd, hrrec⟩)
          · apply unb (dot P.c x1) hx1c
            intro s hs
            have hpos : 0 < (1 + s)⁻¹ := by positivity
            refine ⟨fun i => (1 + s)⁻¹ * x0 i + ((1 + s)⁻¹ * s) * x1 i, ⟨?_, ?_⟩, ?_⟩
            · rw [memD]
              intro i
              rw [dot_comb]
              have h0 := (memD x0).1 hx0D i
              have h1 := (memD x1).1 hx1D i
              calc b i = (1 + s)⁻¹ * b i + ((1 + s)⁻¹ * s) * b i := by field_simp
                _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h0 hpos.le)
                    (mul_le_mul_of_nonneg_left h1 (by positivity))
            · rw [dot_comb, hx1d]
              simp only [mul_zero, add_zero]
              positivity
            · rw [dot_comb, dot_comb, hx1d]
              field_simp
              ring
          · apply unb (dot P.c r) hrc
            intro s hs
            have e : ∀ a, dot a (fun i => x0 i + s * r i) = dot a x0 + s * dot a r := by
              intro a
              have := dot_comb a x0 r 1 s
              simpa using this
            refine ⟨fun i => x0 i + s * r i, ⟨hrrec x0 hx0D s hs, ?_⟩, ?_⟩
            · rw [e, hrd]; simpa using hx0d
            · rw [e, e, hrd]; simp
