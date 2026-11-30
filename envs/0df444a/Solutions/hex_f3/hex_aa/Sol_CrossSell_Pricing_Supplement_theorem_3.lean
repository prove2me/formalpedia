-- Prove2me | solution 1 for CrossSell.Pricing.Supplement.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:24:15.708911+00:00
-- url     : https://prove2.me/submissions/0321d56c-836c-498a-b6f8-9d2647dc0ce3

import Mathlib
import Definitions.hex_d7.hex_b0.Def_CrossSell_Pricing_Supplement_PricingPolicy

open CrossSell
open CrossSell.Pricing
open CrossSell.Pricing.Supplement

theorem solution {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (S : Finset ι) (T : Finset κ) (u c : ι → ℝ) (s : κ → ℝ)
    (v : Option ι → κ → ℝ) (w : κ → ℝ) (δ : ℝ)
    (hδ : 0 ≤ δ) (hw : Admissible S T v w) (hspread : Spread S T v δ) :
    (∃ p r, Constructed S T u c s w p r ∧ SameMarkups S T c p s r) ∧
    (∀ p r, Constructed S T u c s w p r →
      SameMarkups S T c p s r ∧ AlphaOptimal S T u c s v p r (Real.exp (-2 * δ))) := by
        classical
        have scalar : ∀ a m z : ℝ,
            (m-z) * Real.exp (a-m) ≤ Real.exp (a-1-z) ∧
            ((m-z) * Real.exp (a-m) = Real.exp (a-1-z) ↔ m = 1+z) := by
          intro a m z
          have he : Real.exp (a-1-z) = Real.exp (a-m) * Real.exp (m-z-1) := by
            rw [← Real.exp_add]; congr 1 <;> ring
          have hp := Real.exp_pos (a-m)
          have hb := Real.add_one_le_exp (m-z-1)
          constructor
          · rw [he]; nlinarith
          · constructor
            · intro h
              by_contra hn
              have hn' : m-z-1 ≠ 0 := by intro hh; apply hn; linarith
              have hh := Real.add_one_lt_exp hn'
              rw [he] at h
              nlinarith
            · intro h
              rw [he]
              have h1 : m-z = 1 := by linarith
              have h0 : m-z-1 = 0 := by linarith
              rw [h1]; simp
        have root : ∀ A : ℝ, 0 ≤ A → ∃ z : ℝ, 0 ≤ z ∧ A * Real.exp (-1-z) = z := by
          intro A hA
          let f : ℝ → ℝ := fun z => z - A * Real.exp (-1-z)
          have hf : Continuous f := by dsimp [f]; fun_prop
          have h0 : f 0 ≤ 0 := by
            dsimp [f]
            nlinarith [mul_nonneg hA (Real.exp_pos (-1-(0:ℝ))).le]
          have hA' : 0 ≤ f A := by
            have hh : Real.exp (-1-A) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            dsimp [f]; nlinarith [Real.exp_pos (-1-A)]
          obtain ⟨z, hz, hzero⟩ := intermediate_value_Icc hA hf.continuousOn ⟨h0, hA'⟩
          exact ⟨z, hz.1, by dsimp [f] at hzero; linarith⟩
        have opt : ∀ (A : Finset (ι ⊕ κ)) (a d : (ι ⊕ κ) → ℝ),
            ∃ z : ℝ, 0 ≤ z ∧ (∑ i ∈ A, Real.exp (a i-d i-1-z)) = z ∧
            ∀ p : (ι ⊕ κ) → ℝ,
              (∑ i ∈ A, (p i-d i)*Real.exp (a i-p i)) /
                (1+∑ i ∈ A, Real.exp (a i-p i)) ≤ z ∧
              ((∑ i ∈ A, (p i-d i)*Real.exp (a i-p i)) /
                (1+∑ i ∈ A, Real.exp (a i-p i)) = z ↔
                ∀ i ∈ A, p i-d i = 1+z) := by
          intro A a d
          obtain ⟨z, hz, he⟩ := root (∑ i ∈ A, Real.exp (a i-d i))
            (Finset.sum_nonneg (fun i _ => (Real.exp_pos _).le))
          have hroot : (∑ i ∈ A, Real.exp (a i-d i-1-z)) = z := by
            calc
              _ = (∑ i ∈ A, Real.exp (a i-d i)) * Real.exp (-1-z) := by
                rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i hi
                rw [← Real.exp_add]; congr 1 <;> ring
              _ = z := he
          refine ⟨z, hz, hroot, ?_⟩
          intro p
          have hd : 0 < 1+∑ i ∈ A, Real.exp (a i-p i) := by positivity
          have hb : ∀ i ∈ A, (p i-d i-z)*Real.exp (a i-p i) ≤
              Real.exp (a i-d i-1-z) := by
            intro i hi
            convert (scalar (a i-d i) (p i-d i) z).1 using 1 <;> congr 1 <;> ring
          have hsum := Finset.sum_le_sum hb
          have hsplit : (∑ i ∈ A, (p i-d i-z)*Real.exp (a i-p i)) =
              (∑ i ∈ A, (p i-d i)*Real.exp (a i-p i)) -
              z*(∑ i ∈ A, Real.exp (a i-p i)) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro i hi; ring
          constructor
          · apply (div_le_iff₀ hd).2
            rw [hroot, hsplit] at hsum; nlinarith
          · rw [div_eq_iff hd.ne']
            constructor
            · intro hh
              have heq : (∑ i ∈ A, (p i-d i-z)*Real.exp (a i-p i)) =
                  ∑ i ∈ A, Real.exp (a i-d i-1-z) := by rw [hsplit, hroot, hh]; ring
              have heach := (Finset.sum_eq_sum_iff_of_le hb).mp heq
              intro i hi
              apply (scalar (a i-d i) (p i-d i) z).2.mp
              convert heach i hi using 1 <;> congr 1 <;> ring
            · intro hh
              have heq : (∑ i ∈ A, (p i-d i-z)*Real.exp (a i-p i)) =
                  ∑ i ∈ A, Real.exp (a i-d i-1-z) := by
                apply Finset.sum_congr rfl; intro i hi
                convert (scalar (a i-d i) (p i-d i) z).2.mpr (hh i hi) using 1 <;> congr 1 <;> ring
              rw [hsplit, hroot] at heq; nlinarith
        have optS : ∃ z : ℝ, 0 ≤ z ∧ (∑ i ∈ S, Real.exp (u i-c i-1-z)) = z ∧
            ∀ p : ι → ℝ,
              (∑ i ∈ S, (p i-c i)*Real.exp (u i-p i)) /
                (1+∑ i ∈ S, Real.exp (u i-p i)) ≤ z ∧
              ((∑ i ∈ S, (p i-c i)*Real.exp (u i-p i)) /
                (1+∑ i ∈ S, Real.exp (u i-p i)) = z ↔
                ∀ i ∈ S, p i-c i = 1+z) := by
          obtain ⟨z, hz, hr, hb⟩ := opt (S.map Function.Embedding.inl)
            (Sum.elim u (fun _ => 0)) (Sum.elim c (fun _ => 0))
          refine ⟨z, hz, by simpa using hr, ?_⟩
          intro p
          simpa using hb (Sum.elim p (fun _ => 0))
        have optT : ∃ z : ℝ, 0 ≤ z ∧ (∑ l ∈ T, Real.exp (w l-s l-1-z)) = z ∧
            ∀ r : κ → ℝ, auxSec T s w r ≤ z ∧
              (auxSec T s w r = z ↔ ∀ l ∈ T, r l-s l = 1+z) := by
          obtain ⟨z, hz, hr, hb⟩ := opt (T.map Function.Embedding.inr)
            (Sum.elim (fun _ => 0) w) (Sum.elim (fun _ => 0) s)
          refine ⟨z, hz, by simpa using hr, ?_⟩
          intro r
          simpa [auxSec] using hb (Sum.elim (fun _ => 0) r)
        obtain ⟨x, hx, hxr, hxp⟩ := optS
        obtain ⟨y, hy, hyr, hyrp⟩ := optT
        let M : (ι → ℝ) → ℝ := fun p =>
          (∑ i ∈ S, (p i-c i)*Real.exp (u i-p i)) /
            (1+∑ i ∈ S, Real.exp (u i-p i))
        have denpos : ∀ p : ι → ℝ, 0 < mainDenom S u p := by
          intro p; unfold mainDenom; positivity
        have mainid : ∀ (p : ι → ℝ) (t : ℝ), auxMain S u c p t = t + M p := by
          intro p t
          have hs : (∑ i ∈ S, (p i-c i+t)*Real.exp (u i-p i)) =
              (∑ i ∈ S, (p i-c i)*Real.exp (u i-p i)) +
              t*(∑ i ∈ S, Real.exp (u i-p i)) := by
            simp_rw [add_mul]; rw [Finset.sum_add_distrib, Finset.mul_sum]
          simp only [auxMain, Finset.sum_insertNone, mainMargin, mainProb, zero_add]
          simp_rw [← mul_div_assoc]
          simp only [mul_one]
          rw [← Finset.sum_div, ← add_div, hs]
          dsimp [M]
          have hd := (denpos p).ne'
          unfold mainDenom at hd ⊢
          field_simp
          <;> ring
        have probnonneg : ∀ p i, 0 ≤ mainProb S u p i := by
          intro p i; cases i <;> simp only [mainProb] <;> exact div_nonneg (by positivity) (denpos p).le
        have probsum : ∀ p, (∑ i ∈ S.insertNone, mainProb S u p i) = 1 := by
          intro p
          simp only [Finset.sum_insertNone, mainProb]
          rw [← Finset.sum_div, ← add_div]
          exact div_self (denpos p).ne'
        have profitid : ∀ p r, profit S (fun _ => T) u c s v p r =
            M p + ∑ i ∈ S.insertNone, mainProb S u p i * secProfit (fun _ => T) s v r i := by
          intro p r
          unfold profit
          congr 1
          · simp only [M, mainProb, ← mul_div_assoc, ← Finset.sum_div, mainDenom]
          · apply Finset.sum_congr rfl; intro i hi
            simp only [secProfit, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro l hl; ring
        let p₀ : ι → ℝ := fun i => c i + (1+x)
        let r₀ : κ → ℝ := fun l => s l + (1+y)
        have hp₀ : M p₀ = x := (hxp p₀).2.mpr (by intro i hi; dsimp [p₀]; ring)
        have hr₀ : auxSec T s w r₀ = y := (hyrp r₀).2.mpr (by intro l hl; dsimp [r₀]; ring)
        have existsC : Constructed S T u c s w p₀ r₀ := by
          constructor
          · intro r; rw [hr₀]; exact (hyrp r).1
          · intro p; rw [mainid, mainid]; apply add_le_add_right; rw [hp₀]; exact (hxp p).1
        have properties : ∀ p r, Constructed S T u c s w p r →
            M p = x ∧ auxSec T s w r = y ∧
            (∀ i ∈ S, p i-c i=1+x) ∧ (∀ l ∈ T, r l-s l=1+y) := by
          intro p r hc
          have hr : auxSec T s w r = y := le_antisymm (hyrp r).1 (by rw [← hr₀]; exact hc.1 r₀)
          have hp : M p = x := by
            apply le_antisymm (hxp p).1
            have hh := hc.2 p₀
            rw [mainid, mainid, hp₀] at hh
            linarith
          exact ⟨hp, hr, (hxp p).2.mp hp, (hyrp r).2.mp hr⟩
        have markup : ∀ p r, Constructed S T u c s w p r → SameMarkups S T c p s r := by
          intro p r hc
          obtain ⟨_, _, hp, hr⟩ := properties p r hc
          exact ⟨⟨1+x, hp⟩, ⟨1+y, hr⟩⟩
        have valbounds : ∀ l ∈ T, ∀ i ∈ S.insertNone,
            w l-δ ≤ v i l ∧ v i l ≤ w l+δ := by
          intro l hl i hi
          obtain ⟨⟨j, hj, hjv⟩, ⟨k, hk, hkv⟩⟩ := hw l hl
          have h1 := hspread l hl k hk i hi
          have h2 := hspread l hl i hi j hj
          constructor <;> linarith
        let E := Real.exp δ
        let L := Real.exp (-δ)
        have hE : 1 ≤ E := Real.one_le_exp_iff.mpr hδ
        have hEp : 0 ≤ E := (Real.exp_pos _).le
        have hL : L ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hLp : 0 ≤ L := (Real.exp_pos _).le
        have hey : y ≤ E*y := by nlinarith
        have hly : L*y ≤ y := by nlinarith
        have secid : ∀ r i, secProfit (fun _ => T) s v r i =
            (∑ l ∈ T, (r l-s l)*Real.exp (v i l-r l)) /
            (1+∑ l ∈ T, Real.exp (v i l-r l)) := by
          intro r i
          simp only [secProfit, secProb, ← mul_div_assoc, ← Finset.sum_div]
        have secupper : ∀ r i, i ∈ S.insertNone →
            secProfit (fun _ => T) s v r i ≤ E*y := by
          intro r i hi
          have hd : 0 < 1+∑ l ∈ T, Real.exp (v i l-r l) := by positivity
          have hb : ∀ l ∈ T, (r l-s l-E*y)*Real.exp (v i l-r l) ≤
              E*Real.exp (w l-s l-1-y) := by
            intro l hl
            calc
              _ ≤ Real.exp (v i l-s l-1-E*y) := by
                convert (scalar (v i l-s l) (r l-s l) (E*y)).1 using 1 <;> congr 1 <;> ring
              _ ≤ E*Real.exp (w l-s l-1-y) := by
                dsimp [E]
                rw [← Real.exp_add]
                apply Real.exp_le_exp.mpr
                have hh := (valbounds l hl i hi).2
                linarith
          have hs := Finset.sum_le_sum hb
          rw [← Finset.mul_sum, hyr] at hs
          have hid : (∑ l ∈ T, (r l-s l-E*y)*Real.exp (v i l-r l)) =
              (∑ l ∈ T, (r l-s l)*Real.exp (v i l-r l)) -
              E*y*(∑ l ∈ T, Real.exp (v i l-r l)) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro l hl; ring
          rw [hid] at hs
          rw [secid]
          apply (div_le_iff₀ hd).2
          nlinarith
        have seclower : ∀ r, (∀ l ∈ T, r l-s l=1+y) → ∀ i ∈ S.insertNone,
            L*y ≤ secProfit (fun _ => T) s v r i := by
          intro r hr i hi
          let B := ∑ l ∈ T, Real.exp (v i l-r l)
          have hB : 0 ≤ B := Finset.sum_nonneg (fun l _ => (Real.exp_pos _).le)
          have hBl : L*y ≤ B := by
            rw [← hyr, Finset.mul_sum]
            apply Finset.sum_le_sum
            intro l hl
            dsimp [L]
            rw [← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have hh := (valbounds l hl i hi).1
            have hh' := hr l hl
            linarith
          have hn : (∑ l ∈ T, (r l-s l)*Real.exp (v i l-r l)) = (1+y)*B := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro l hl; rw [hr l hl]
          rw [secid, hn]
          change L*y ≤ (1+y)*B/(1+B)
          apply (le_div_iff₀ (by linarith : 0 < 1+B)).2
          nlinarith [mul_nonneg (sub_nonneg.mpr hly) hB]
        have upper : ∀ p r, profit S (fun _ => T) u c s v p r ≤ x+E*y := by
          intro p r
          rw [profitid]
          have hs : (∑ i ∈ S.insertNone, mainProb S u p i * secProfit (fun _ => T) s v r i) ≤ E*y := by
            calc
              _ ≤ ∑ i ∈ S.insertNone, mainProb S u p i * (E*y) :=
                Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (secupper r i hi) (probnonneg p i))
              _ = E*y := by rw [← Finset.sum_mul, probsum, one_mul]
          have hp := (hxp p).1
          change M p ≤ x at hp
          linarith
        have lower : ∀ p r, Constructed S T u c s w p r →
            x+L*y ≤ profit S (fun _ => T) u c s v p r := by
          intro p r hc
          obtain ⟨hp, _, _, hr⟩ := properties p r hc
          rw [profitid, hp]
          apply add_le_add_right
          calc
            L*y = ∑ i ∈ S.insertNone, mainProb S u p i * (L*y) := by
              rw [← Finset.sum_mul, probsum, one_mul]
            _ ≤ _ := Finset.sum_le_sum (fun i hi =>
              mul_le_mul_of_nonneg_left (seclower r hr i hi) (probnonneg p i))
        have hα : Real.exp (-2*δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hαE : Real.exp (-2*δ)*E = L := by
          dsimp [E, L]; rw [← Real.exp_add]; congr 1 <;> ring
        refine ⟨⟨p₀, r₀, existsC, markup p₀ r₀ existsC⟩, ?_⟩
        intro p r hc
        refine ⟨markup p r hc, ?_⟩
        intro p' r'
        calc
          Real.exp (-2*δ) * profit S (fun _ => T) u c s v p' r' ≤
              Real.exp (-2*δ) * (x+E*y) :=
            mul_le_mul_of_nonneg_left (upper p' r') (Real.exp_pos _).le
          _ ≤ x+L*y := by
            rw [mul_add, ← mul_assoc, hαE]
            nlinarith
          _ ≤ profit S (fun _ => T) u c s v p r := lower p r hc
