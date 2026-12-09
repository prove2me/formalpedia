-- Prove2me | solution 1 for Noba2021.Bridges.nestedBarrierSwitchAtoms
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:27:41.614985+00:00
-- url     : https://prove2.me/submissions/05b09cd9-db0f-43ea-b482-86bf9dc9b44a

import Theorems.hex_6c.hex_c6.Thm_Noba2021_Bridges_stieltjesPostJumpClip
import Mathlib
open MeasureTheory Set Filter Function
open scoped Topology
set_option autoImplicit false

theorem solution (Y Z : ℝ → ℝ) (L R U V : StieltjesFunction ℝ) (a t ε g : ℝ)
    (ha : 0 < a) (hε : 0 ≤ ε) (hg : g ∈ Icc 0 ε)
    (hb : ∀ s, Y s-L s+R s ∈ Icc 0 a)
    (hc : ∀ s, Z s-U s+V s ∈ Icc 0 (a+ε))
    (hL : L.measure {s | Y s-L s+R s < a} = 0)
    (hR : R.measure {s | 0 < Y s-L s+R s} = 0)
    (hU : U.measure {s | Z s-U s+V s < a+ε} = 0)
    (hV : V.measure {s | 0 < Z s-U s+V s} = 0)
    (hpre : Z t-leftLim U t+leftLim V t = Y t-leftLim L t+leftLim R t+g) :
    let z := Y t-leftLim L t+leftLim R t
    let l := (L t-leftLim L t)-(U t-leftLim U t)
    let r := (R t-leftLim R t)-(V t-leftLim V t)
    (a ≤ z → r=0 ∧ l=max 0 (z-a)-max 0 ((z-a)-(ε-g))) ∧
    (z ≤ 0 → l=0 ∧ r=max 0 (-z)-max 0 (-z-g)) ∧
    Z t-U t+V t-(Y t-L t+R t)=g+l-r := by
  dsimp only
  let z := Y t-leftLim L t+leftLim R t
  obtain ⟨hl,hr,_⟩ := Noba2021.Bridges.stieltjesPostJumpClip Y L R a t ha hb hL hR
  obtain ⟨hu,hv,_⟩ := Noba2021.Bridges.stieltjesPostJumpClip Z U V (a+ε) t
    (by linarith) hc hU hV
  change Z t-leftLim U t+leftLim V t = z+g at hpre
  change L t-leftLim L t=max 0 (z-a) at hl
  change R t-leftLim R t=max 0 (-z) at hr
  rw [hpre] at hu hv
  change (a ≤ z → _) ∧ (z ≤ 0 → _) ∧ _
  refine ⟨?_,?_,?_⟩
  · intro h
    rw [hr,hv,hl,hu,max_eq_left (show -z ≤ 0 by linarith),
      max_eq_left (show -(z+g) ≤ 0 by linarith [hg.1]),sub_self]
    refine ⟨rfl,?_⟩
    rw [show z+g-(a+ε)=z-a-(ε-g) by ring]
  · intro h
    rw [hr,hv,hl,hu,max_eq_left (show z-a ≤ 0 by linarith),
      max_eq_left (show z+g-(a+ε) ≤ 0 by linarith [hg.2]),sub_self]
    refine ⟨rfl,?_⟩
    rw [show -(z+g)=-z-g by ring]
  · dsimp [z] at hpre
    linarith
