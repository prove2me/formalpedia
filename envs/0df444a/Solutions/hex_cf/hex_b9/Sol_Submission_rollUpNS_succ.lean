-- Prove2me | solution 1 for Submission.rollUpNS_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:20:09.1798+00:00
-- url     : https://prove2.me/submissions/a362e508-d533-45c3-8ad4-564cbc294f59

module
public import Definitions.hex_2f.hex_e3.Def_RamanujanNested
public import Definitions.hex_86.hex_ae.Def_RamanujanNested_Solution

set_option autoImplicit true
@[expose] public section

namespace Submission
theorem _root_.solution (n : ℕ) (a : ℕ → ℝ) (T : ℝ) (k : ℕ) :
    Submission.rollUpNS n a T (k + 1) =
      ((-1 : ℝ) ^ n + a 1 * Submission.rollUpNS n (fun j => a (j + 1)) T k) ^
        (1 / (n : ℝ)) := rfl
end Submission
