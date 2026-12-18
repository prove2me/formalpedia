-- Prove2me | solution 1 for AutobidShopping.example_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:48:21.46705+00:00
-- url     : https://prove2.me/submissions/8acf18de-6ec3-448d-b898-a89281e91b55

import Mathlib
import Definitions.hex_3d.hex_d2.Def_AutobidShopping_Model
import Definitions.hex_b8.hex_47.Def_AutobidShopping_Payments

open AutobidShopping Filter Topology
theorem solution :
    let c : Fin 3 → ℝ := ![1, 7 / 10, 1 / 2]
    let b : Item 2 2 → ℝ := fun x => ![![10, 8], ![15, 6]] x.1 x.2
    (∃ a : Alloc 2 2, IsValid b a) ∧
    ∀ a : Alloc 2 2, IsValid b a →
      (a 0 = (1, 0) ∧ a 1 = (0, 0) ∧ a 2 = (0, 1) ∧ a 3 = (1, 1)) ∧
      (ctr c 0 * gspPrice b a 0 = 10 ∧ ctr c 1 * gspPrice b a 1 = 21 / 5 ∧
        ctr c 2 * gspPrice b a 2 = 3) ∧
      gspPayment c b a 0 = 36 / 5 ∧ gspPayment c b a 1 = 10 ∧
      othersBidWelfare c b a 1 = 11 ∧ othersBidWelfare c b a 0 = 15 ∧
      optBidWelfareWithout c b 1 = 78 / 5 ∧ optBidWelfareWithout c b 0 = 96 / 5 ∧
      vcgPayment c b a 1 = 23 / 5 ∧ vcgPayment c b a 0 = 21 / 5 := by
  classical
  dsimp only
  let c : Fin 3 → ℝ := ![1, 7/10, 1/2]
  let b : Item 2 2 → ℝ := fun x => ![![10,8],![15,6]] x.1 x.2
  let d : Alloc 2 2 := Equiv.ofBijective (![(1,0),(0,0),(0,1),(1,1)] : Fin 4 → Item 2 2) (by decide)
  have ds : ∀ t : Fin 4, d t = (![(1,0),(0,0),(0,1),(1,1)] : Fin 4 → Item 2 2) t := fun _ => rfl
  have valid : IsValid b d := by
    intro s t h; fin_cases s <;> fin_cases t <;> norm_num [d,Equiv.ofBijective,b,Fin.le_def] at h <;> norm_num [d,Equiv.ofBijective,b,Fin.le_def]
  refine ⟨⟨d,valid⟩,?_⟩
  intro q hq
  have inj : Function.Injective b := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> norm_num [b] at *
  have hqd : q=d := by
    have h := Tuple.unique_antitone (f := b ∘ d) (σ := q.trans d.symm) (τ := Equiv.refl _)
      (by intro s t h; simpa [Function.comp_def] using (show b (q t) ≤ b (q s) from hq s t h)) (by exact fun _ _ h => valid _ _ h)
    ext t : 1
    apply inj
    simpa [Function.comp_def] using congrFun h t
  subst q
  have univ4 : (Finset.univ : Finset (Fin (2*2))) = {0,1,2,3} := by decide
  have pr (t : Fin 4) : gspPrice b d t = (![10,6,6,0] : Fin 4 → ℝ) t := by
    let sets : Fin 4 → Finset (Fin 4) := ![{1,2},{3},{3},∅]
    have hs (u : Fin 4) : (Finset.univ.filter (fun s => u<s ∧ (d s).1 ≠ (d u).1)) = sets u := by
      fin_cases u <;> decide
    unfold gspPrice
    rw [hs]
    fin_cases t <;> norm_num [sets,d,Equiv.ofBijective,b,Finset.sup'_insert,Matrix.cons_val_two,Matrix.cons_val_three] <;> first | exact (by norm_num : (8:ℝ) ≤ 10) | rfl
  have best (i : Fin 2) (o : Alloc 2 2) (hv : IsValid (removeBidder b i) o) :
      optBidWelfareWithout c b i = bidWelfare c (removeBidder b i) o := by
    apply le_antisymm _ (Finset.le_sup' _ (Finset.mem_univ o))
    apply Finset.sup'_le; intro p _
    have hc : Antitone (fun t : Fin 4 => ctr c t) := by
      intro s t h; fin_cases s <;> fin_cases t <;> norm_num [ctr,c,Fin.le_def] at *
    have hb : Antitone (fun t => removeBidder b i (o t)) := fun _ _ h => hv _ _ h
    simpa [bidWelfare] using (hc.monovary hb).sum_mul_comp_perm_le_sum_mul (σ := p.trans o.symm)
  let o₀ : Alloc 2 2 := Equiv.ofBijective (![(1,0),(1,1),(0,0),(0,1)] : Fin 4 → Item 2 2) (by decide)
  let o₁ : Alloc 2 2 := Equiv.ofBijective (![(0,0),(0,1),(1,0),(1,1)] : Fin 4 → Item 2 2) (by decide)
  have v₀ : IsValid (removeBidder b 0) o₀ := by
    intro s t h; fin_cases s <;> fin_cases t <;> norm_num [removeBidder,b,o₀,Equiv.ofBijective,Fin.le_def] at *
  have v₁ : IsValid (removeBidder b 1) o₁ := by
    intro s t h; fin_cases s <;> fin_cases t <;> norm_num [removeBidder,b,o₁,Equiv.ofBijective,Fin.le_def] at *
  have h0 : optBidWelfareWithout c b 0 = 96/5 := by
    rw [best 0 o₀ v₀,bidWelfare,Fin.sum_univ_four]
    change (1:ℝ)*15 + 7/10*6 + 1/2*0 + 0*0 = _
    norm_num
  have h1 : optBidWelfareWithout c b 1 = 78/5 := by
    rw [best 1 o₁ v₁,bidWelfare,Fin.sum_univ_four]
    change (1:ℝ)*10 + 7/10*8 + 1/2*0 + 0*0 = _
    norm_num
  have p0 : gspPrice b d 0 = 10 := pr 0
  have p1 : gspPrice b d 1 = 6 := pr 1
  have p2 : gspPrice b d 2 = 6 := pr 2
  have p3 : gspPrice b d 3 = 0 := pr 3
  have g0 : gspPayment c b d 0 = 36/5 := by
    rw [gspPayment,Fin.sum_univ_four,p0,p1,p2,p3]
    change (0:ℝ) + 7/10*6 + 1/2*6 + 0 = _
    norm_num
  have g1 : gspPayment c b d 1 = 10 := by
    rw [gspPayment,Fin.sum_univ_four,p0,p1,p2,p3]
    change (1:ℝ)*10 + 0 + 0 + 0*0 = _
    norm_num
  have u1 : othersBidWelfare c b d 1 = 11 := by
    rw [othersBidWelfare,Fin.sum_univ_four]
    change (0:ℝ)+7/10*10+1/2*8+0 = _
    norm_num
  have u0 : othersBidWelfare c b d 0 = 15 := by
    rw [othersBidWelfare,Fin.sum_univ_four]
    change (1:ℝ)*15+0+0+0*6 = _
    norm_num
  refine ⟨⟨rfl,rfl,rfl,rfl⟩,⟨?_,?_,?_⟩,g0,g1,u1,u0,h1,h0,?_,?_⟩
  · change ctr c 0 * gspPrice b d 0 = 10
    rw [p0]; change (1:ℝ)*10=10; norm_num
  · change ctr c 1 * gspPrice b d 1 = 21/5
    rw [p1]; change (7/10:ℝ)*6=_; norm_num
  · change ctr c 2 * gspPrice b d 2 = 3
    rw [p2]; change (1/2:ℝ)*6=_; norm_num
  · change vcgPayment c b d 1 = 23/5
    rw [vcgPayment,h1,u1]; norm_num
  · change vcgPayment c b d 0 = 21/5
    rw [vcgPayment,h0,u0]; norm_num
