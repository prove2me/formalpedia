-- Prove2me | solution 1 for CatalyticTreeEval.Main.innerProgram_algebra
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:18:02.79655+00:00
-- url     : https://prove2.me/submissions/8ebcbf6c-eb4b-4cf2-a4ba-1de8b9dcdaac

import Definitions.hex_7a.hex_f0.Def_CatalyticTreeEval_Main_RegisterProgram

open CatalyticTreeEval.Main

private def a179_combin_pair (i : Fin 6) : Fin 6 :=
  if i = 0 then 5 else if i = 1 then 2 else if i = 2 then 1 else
    if i = 3 then 4 else if i = 4 then 3 else 0

private theorem a179_combin_pair_inv (i : Fin 6) :
    a179_combin_pair (a179_combin_pair i) = i := by
  fin_cases i <;> decide

private theorem a179_combin_pair_ne (i : Fin 6) : a179_combin_pair i ≠ i := by
  fin_cases i <;> decide

theorem solution {m d l : ℕ} (U V : Label l → Vec m d)
    (x : Fin 2 → Label l) (R : Registers m d) :
    (innerProgram U V x R).1 = (R 0 ⬝ᵥ V (x 0)) + (R 1 ⬝ᵥ V (x 1)) ∧
    execute U V x R (innerProgram U V x R).2 = R ∧
    InversePairs (innerProgram U V x R).2 ∧
    ((innerProgram U V x R).2.filter fun op =>
      match op with | .query _ _ _ => true | _ => false).length = 4 := by
  constructor
  · simp [innerProgram, oracle, addAt, swapAt, add_dotProduct, dotProduct_add]
    rw [dotProduct_comm (R 1) (R 0), dotProduct_comm (V (x 0)) (R 0)]
    ring
  constructor
  · funext i
    fin_cases i <;>
      simp [innerProgram, execute, RegisterOp.apply, oracle, addAt, swapAt]
  constructor
  · let σ : Equiv.Perm (Fin 6) :=
      ⟨a179_combin_pair, a179_combin_pair, a179_combin_pair_inv, a179_combin_pair_inv⟩
    refine ⟨σ, ?_, ?_, ?_⟩
    · change Function.Involutive a179_combin_pair
      exact a179_combin_pair_inv
    · change ∀ i : Fin 6, a179_combin_pair i ≠ i
      exact a179_combin_pair_ne
    · change ∀ i : Fin 6,
        ([RegisterOp.swap 0 1, .query 1 true 0, .query (-1) true 0,
          .query 1 true 1, .query (-1) true 1, .swap 0 1] : List (RegisterOp m d)).get
          (a179_combin_pair i) =
        (([RegisterOp.swap 0 1, .query 1 true 0, .query (-1) true 0,
          .query 1 true 1, .query (-1) true 1, .swap 0 1] : List (RegisterOp m d)).get i).inverse
      intro i
      fin_cases i <;> simp [a179_combin_pair, RegisterOp.inverse]
  · rfl
