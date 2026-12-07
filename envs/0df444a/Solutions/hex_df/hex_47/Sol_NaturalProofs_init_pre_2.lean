-- Prove2me | solution 2 for NaturalProofs.init_pre
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:15:50.591482+00:00
-- url     : https://prove2.me/submissions/d3aacc40-f98b-408f-bd80-1b9195fdea89

module
public import Definitions.hex_c3.hex_41.Def_NaturalProofs_Circuits
public import Definitions.hex_ab.hex_51.Def_NaturalProofs_Prob
public import Definitions.hex_a6.hex_63.Def_NaturalProofs_GGM
set_option autoImplicit true
@[expose] public section
public section
open NaturalProofs
open MCircuit
variable (G : (k : ℕ) → (Fin k → Bool) → Fin (2 * k) → Bool)
theorem solution {n : ℕ} (i : ℕ) (x : Fin n → Bool) : Fin.init (pre (i + 1) x) = pre i x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
