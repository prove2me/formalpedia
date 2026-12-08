-- Prove2me | solution 3 for NaturalProofs.expand_pre
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:49:37.553486+00:00
-- url     : https://prove2.me/submissions/a2eed1ee-0f95-48ab-b3db-f851b7babdc6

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold expand; try unfold pre; try unfold List.ofFn; first | rfl | omega | ring | norm_num | simp_all | grind)
