-- Prove2me | solution 2 for NaturalProofs.expand_pre
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:21:45.288137+00:00
-- url     : https://prove2.me/submissions/fd18ff7f-da8a-4bb5-a621-bace7bb66536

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
theorem solution {k n : ℕ} (i : ℕ) (M : (Fin i → Bool) → Fin (2 * k) → Bool)
    (x : Fin n → Bool) :
    expand M (pre (i + 1) x) = half ((List.ofFn x).getD i false) (M (pre i x)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
