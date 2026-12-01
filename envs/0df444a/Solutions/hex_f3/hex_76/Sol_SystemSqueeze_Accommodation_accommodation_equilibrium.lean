-- Prove2me | solution 1 for SystemSqueeze.Accommodation.accommodation_equilibrium
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T19:30:47.033394+00:00
-- url     : https://prove2.me/submissions/545ac6db-f39b-4e31-ad8e-5322fd8e6dd3

import Definitions.hex_41.hex_39.Def_SystemSqueeze_Accommodation_Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SystemSqueeze.Accommodation

/-- §4.2 B, pp. 11–12: the unique price equilibrium of the accommodation subgame is
`P_{C_A} = UC/3 + γUI/6`, `P_{C_B} = UC/3 − γUI/3`, `P_{I_A} = UI/2`, with profits
`Π_A^{(ii)} = (UI²(9 − 5γ²) + 4UC² − 8γUCUI)/(36(1+γ)(1−γ))` and
`Π_B^{(ii)} = (UC − γUI)²/(9(1+γ)(1−γ))` (the printed `Π_B^{(ii)}` carries a stray factor
`(1 − γ)` in the numerator; this is the corrected value). -/
theorem _root_.solution (UC UI γ : ℝ) (h : Standing UC UI γ) (p : AccPrices) :
    (IsAccEq UC UI γ p ↔
      p.pCA = UC / 3 + γ * UI / 6 ∧ p.pCB = UC / 3 - γ * UI / 3 ∧ p.pIA = UI / 2) ∧
    (IsAccEq UC UI γ p →
      profitA1 UC UI γ p =
          (UI ^ 2 * (9 - 5 * γ ^ 2) + 4 * UC ^ 2 - 8 * γ * UC * UI) /
            (36 * (1 + γ) * (1 - γ)) ∧
        profitB1 UC UI γ p = (UC - γ * UI) ^ 2 / (9 * (1 + γ) * (1 - γ))) := by
  classical
  let D := (1+γ)*(1-γ)
  have hD : 0 < D := mul_pos (by linarith [h.2.2.1]) (by linarith [h.2.2.2.1])
  have hg : 0 ≤ 1 - γ^2 := by dsimp [D] at hD; nlinarith only [hD]
  let A (x y t : ℝ) := x*(UC-(x+y)-γ*(UI-t)) + t*(UI-t-γ*(UC-(x+y)))
  let B (x y t : ℝ) := y*(UC-(x+y)-γ*(UI-t))
  have hA (p : AccPrices) : profitA1 UC UI γ p * D = A p.pCA p.pCB p.pIA := by
    change (p.pCA * ((UC-(p.pCA+p.pCB)-γ*(UI-p.pIA))/D) +
      p.pIA * ((UI-p.pIA-γ*(UC-(p.pCA+p.pCB)))/D))*D = _
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_mul_cancel₀ _ hD.ne']
  have hB (p : AccPrices) : profitB1 UC UI γ p * D = B p.pCA p.pCB p.pIA := by
    change (p.pCB * ((UC-(p.pCA+p.pCB)-γ*(UI-p.pIA))/D))*D = _
    rw [← mul_div_assoc,div_mul_cancel₀ _ hD.ne']
  let x := p.pCA
  let y := p.pCB
  let t := p.pIA
  let x₀ := UC/3+γ*UI/6
  let y₀ := UC/3-γ*UI/3
  let t₀ := UI/2
  have equiv : IsAccEq UC UI γ p ↔ x=x₀ ∧ y=y₀ ∧ t=t₀ := by
    constructor
    · rintro ⟨ha,hb⟩
      have ha' (a s : ℝ) : A a y s ≤ A x y t := by
        have hh := mul_le_mul_of_nonneg_right (ha a s) hD.le
        rw [hA,hA] at hh
        exact hh
      have hb' (b : ℝ) : B x b t ≤ B x y t := by
        have hh := mul_le_mul_of_nonneg_right (hb b) hD.le
        rw [hB,hB] at hh
        exact hh
      let i := (UC-y-γ*UI+2*γ*t)/2
      let j := (UI-γ*UC+2*γ*x+γ*y)/2
      let k := (UC-x-γ*(UI-t))/2
      have hx : x=i := by
        have hh := ha' i t
        dsimp [A,i] at hh
        have hsq : (x-i)^2 ≤ 0 := by dsimp [i]; nlinarith only [hh]
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
      have ht : t=j := by
        have hh := ha' x j
        dsimp [A,j] at hh
        have hsq : (t-j)^2 ≤ 0 := by dsimp [j]; nlinarith only [hh]
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
      have hy : y=k := by
        have hh := hb' k
        dsimp [B,k] at hh
        have hsq : (y-k)^2 ≤ 0 := by dsimp [k]; nlinarith only [hh]
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
      have heq : (1-γ^2)*(UI-2*t)=0 := by
        have hh := congrArg (γ * ·) hx
        dsimp [i,j] at hh hx ht
        nlinarith only [hh,ht]
      have hpos : 0 < 1-γ^2 := by dsimp [D] at hD; nlinarith only [hD]
      have ht' : t=t₀ := by
        have hz := (mul_eq_zero.mp heq).resolve_left hpos.ne'
        dsimp [t₀]
        linarith only [hz]
      dsimp [i,k] at hx hy
      rw [ht'] at hx hy
      dsimp [t₀] at hx hy
      exact ⟨by dsimp [x₀]; linarith only [hx,hy],by dsimp [y₀]; linarith only [hx,hy],ht'⟩
    · rintro ⟨hx,hy,ht⟩
      constructor
      · intro a i
        apply le_of_mul_le_mul_right _ hD
        rw [hA,hA]
        change A a y i ≤ A x y t
        rw [hx,hy,ht]
        have hh := sq_nonneg ((a-x₀)-γ*(i-t₀))
        have hh' := mul_nonneg hg (sq_nonneg (i-t₀))
        dsimp [A,x₀,y₀,t₀] at hh hh' ⊢
        nlinarith only [hh,hh']
      · intro b
        apply le_of_mul_le_mul_right _ hD
        rw [hB,hB]
        change B x b t ≤ B x y t
        rw [hx,hy,ht]
        have hh := sq_nonneg (b-y₀)
        dsimp [B,x₀,y₀,t₀] at hh ⊢
        nlinarith only [hh]
  refine ⟨equiv,?_⟩
  intro hp
  obtain ⟨hx,hy,ht⟩ := equiv.mp hp
  have hg1 : 0 < 1+γ := by linarith [h.2.2.1]
  have hg2 : 0 < 1-γ := by linarith [h.2.2.2.1]
  change x = _ at hx
  change y = _ at hy
  change t = _ at ht
  have ha := hA p
  have hb := hB p
  change profitA1 UC UI γ p * D = A x y t at ha
  change profitB1 UC UI γ p * D = B x y t at hb
  rw [hx,hy,ht] at ha hb
  constructor
  · apply (eq_div_iff (by positivity : 36*(1+γ)*(1-γ) ≠ 0)).2
    dsimp [A,D,x₀,y₀,t₀] at ha
    nlinarith only [ha]
  · apply (eq_div_iff (by positivity : 9*(1+γ)*(1-γ) ≠ 0)).2
    dsimp [B,D,x₀,y₀,t₀] at hb
    nlinarith only [hb]


end SystemSqueeze.Accommodation
