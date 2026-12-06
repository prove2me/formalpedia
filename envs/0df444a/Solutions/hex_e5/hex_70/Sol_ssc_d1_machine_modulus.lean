-- Prove2me | solution 1 for ssc_d1_machine_modulus
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:08:49.654069+00:00
-- url     : https://prove2.me/submissions/2c36d68f-d84e-453b-8ccb-8bd13a3e52fb

import Definitions.hex_c9.hex_25.Def_SscModulusInput
import Theorems.hex_64.hex_17.Thm_ssc_d1_modulus_selection
import Theorems.hex_b1.hex_1f.Thm_ssc_d1_modulus_search
import Theorems.hex_8c.hex_d5.Thm_ssc_tm_polynomial_routine

open Ssc Ssc.D1 Ssc.WordCode Ssc.StackCode

set_option maxRecDepth 8192
attribute [local irreducible] ModulusInput.program

/-- A fixed four-symbol Turing machine reads the original D.1 input and computes
the chosen extension polynomial in polynomial time and polynomial tape space. -/
theorem solution (C : ℕ) (density : 0<C) :
    ∃ (q : ℕ) (M : Machine q) (d : ℕ),0<d ∧ ∀ (I : Input),2≤I.s →
      let e := extensionDegree C I.s
      let N := I.s+(encode I).length+2
      ∃ (w : Fin e→Bool) (t : ℕ),selectModulus e=some w ∧
        Irreducible ((wordPolynomial (R:=ℤ) w).map (Int.castRingHom (ZMod 2))) ∧
        t≤N^d ∧ HaltsUsing M (encode I) (fun bits=>bits=List.ofFn w) t (N^d) := by
  obtain ⟨q,M,d,positive,run⟩ := ssc_tm_polynomial_routine (k:=65) (ModulusInput.program C).proc (ModulusInput.polynomial C)
  refine ⟨q,M,d,positive,?_⟩
  intro I large
  let e := extensionDegree C I.s
  let N := I.s+(encode I).length+2
  have scale : 0<C*I.s := Nat.mul_pos density (by omega)
  have base : 0<2*(C*I.s)*(I.s+1) := by positivity
  have pos : 0<e := Nat.clog_pos (by decide) (Nat.succ_lt_succ base)
  obtain ⟨w,chosen,_,_,_,irred⟩ := (ssc_d1_modulus_search e pos).1
  obtain ⟨t,cost,tr⟩ := run N (encode I) (by dsimp [N]; omega) (by dsimp [N]; omega) (QueryLayout.cleanNetwork I)
  let s := initialBanks 65 (encode I)
  have raw : s 0=(encode I).flatMap symbolBits := by simp [s,initialBanks]
  have computed := ModulusInput.value C I s raw
  have select_eq := ssc_d1_modulus_selection e (List.replicate e false) (List.replicate (2^e) true)
    List.length_replicate List.length_replicate
  have ans : (ModulusInput.program C).proc.result s 0=List.ofFn w :=
    computed.trans (select_eq.trans (by rw [chosen]; rfl))
  refine ⟨w,t,chosen,irred,cost,?_⟩
  change HaltsUsing M (encode I) (fun out=>out=(ModulusInput.program C).proc.result s 0) t (N^d) at tr
  rwa [ans] at tr
