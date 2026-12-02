-- Prove2me | solution 2 for PPN.static_isotropic_metric_gr
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T00:29:46.592865+00:00
-- url     : https://prove2.me/submissions/2975c765-89a1-4e63-9c96-c3969204346f

import Definitions.hex_84.hex_68.Def_PPN
import Mathlib
import Mathlib.Tactic

/-!
The static isotropic example "ds²=−A(r)dt²+B(r)dr²+r²dΩ²" with
"A(r)=1−2u+2(β−γ)u" and "B(r)=1+2γu": in Einstein gravity (β = γ = 1) the
(β−γ) term drops and the coefficients take Schwarzschild form 1−2u, 1+2u —
"the parameters β and γ are both equal to 1 in Einstein gravity".
-/

namespace PPN

theorem _root_.solution (u : ℝ) :
    PPN.A_static PPN.grPPN u = 1 - 2 * u ∧ PPN.B_static PPN.grPPN u = 1 + 2 * u  := by
  intros
  simp [grPPN, A_static, B_static]
  done


end PPN
