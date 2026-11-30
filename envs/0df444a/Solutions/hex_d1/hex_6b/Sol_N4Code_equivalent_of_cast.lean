-- Prove2me | solution 1 for N4Code.equivalent_of_cast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:59:55.659799+00:00
-- url     : https://prove2.me/submissions/7e03e84d-02fb-4615-adc5-599cd9603005

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_4a.hex_9b.Thm_N4Code_cast_code_apply

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {m n : ℕ} (h : m = n) {C D : Code m} (hCD : Equivalent C D) :
    Equivalent (cast (congrArg Code h) C) (cast (congrArg Code h) D) := by
  rcases hCD with ⟨ρ, p, f, heq⟩
  refine ⟨ρ, Equiv.ofBijective (fun u : Fin n => Fin.cast h (p (Fin.cast h.symm u))) ?_,
    fun u => f (Fin.cast h.symm u), ?_⟩
  · constructor
    · intro a b hab
      apply Fin.ext
      have h1 : Fin.cast h.symm (Fin.cast h (p (Fin.cast h.symm a))) =
          Fin.cast h.symm (Fin.cast h (p (Fin.cast h.symm b))) := by
        simpa using (congrArg (fun x : Fin n => Fin.cast h.symm x) hab)
      have h2 : p (Fin.cast h.symm a) = p (Fin.cast h.symm b) := by simpa using h1
      have h3 : Fin.cast h.symm a = Fin.cast h.symm b := p.injective h2
      have h4 : Fin.cast h (Fin.cast h.symm a) = Fin.cast h (Fin.cast h.symm b) := by rw [h3]
      exact congrArg Fin.val h4
    · intro u
      refine ⟨Fin.cast h (p.symm (Fin.cast h.symm u)), ?_⟩
      apply Fin.ext
      simp
  · intro u
    change (cast (congrArg Code h) D) ((fun u : Fin n => Fin.cast h (p (Fin.cast h.symm u))) u) =
      rowPermute ρ (if (fun u => f (Fin.cast h.symm u)) u = true then flipCol ((cast (congrArg Code h) C) u)
        else (cast (congrArg Code h) C) u)
    have hc1 : (cast (congrArg Code h) D) (Fin.cast h (p (Fin.cast h.symm u))) =
        D (p (Fin.cast h.symm u)) := by
      rw [cast_code_apply h D (Fin.cast h (p (Fin.cast h.symm u)))]
      simp
    have hc2 : (cast (congrArg Code h) C) u = C (Fin.cast h.symm u) := by
      exact cast_code_apply h C u
    rw [hc1, hc2]
    exact heq (Fin.cast h.symm u)
end N4Code
