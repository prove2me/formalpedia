-- Prove2me | Theorems.hex_3a.hex_e9.Thm_FacilityIncompatibilities_UniformMatroid_LS_oracle_protocol_machine_explicit
-- name    : FacilityIncompatibilities.UniformMatroid.LS.oracle_protocol_machine_explicit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T00:00:02.97883+00:00
-- url     : https://prove2.me/theorems/3ae9dbeb-ff55-4d97-be9e-aa57a643ae01
-- title:
--   Polynomial-time CPUs give oracle machines with an explicit clock
-- statement:
--   Every polynomial-time CPU (a function on bit strings) yields an oracle Turing machine $M$ and a polynomial $p$ such that for every oracle $O$, polynomials $T,B$ and input $x$: whenever the CPU has a protocol trace with $O$ from $00x$ of at most $T(|x|)$ oracle calls and message sizes at most $B(|x|)$ ending with output $w$, the machine halts by the explicit time
--   $$3\big((T+2)(p\circ B+5B+18)+2X+8\big)+1$$
--   (evaluated at $|x|$) with output $w$. This is a clock-explicit, per-input form of the platform theorem `StudentTeacher976.Adaptivity.oracle_protocol_machine`.
-- source:
--   Variant (explicit clock, per-input trace) of StudentTeacher976.Adaptivity.oracle_protocol_machine on this platform

import Definitions.hex_0e.hex_a1.Def_StudentTeacher976_Adaptivity_OracleProtocol
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
set_option autoImplicit false

open QAdvFew.PoQOracle QAdvFew.PoQOracle.OTM.FiniteControl Turing.MultiTapeTM

namespace FacilityIncompatibilities.UniformMatroid.LS

theorem oracle_protocol_machine_explicit (cpu : List Bool → List Bool)
    (hcpu : ComputableInPolyTime cpu encBits encBits) :
    ∃ (M : OTM) (p : Polynomial ℕ), ∀ (O : Oracle) (T B : Polynomial ℕ) (x out : List Bool) (steps : ℕ),
      steps ≤ T.eval x.length →
      OracleDriver.Trace cpu O (B.eval x.length) (OracleDriver.shifted x) out steps →
        M.result O x ((3*((T+2)*(p.comp B+5*B+18)+2*Polynomial.X+8)+1).eval x.length) =
          some (out.head?.getD false) ∧
        M.output O x ((3*((T+2)*(p.comp B+5*B+18)+2*Polynomial.X+8)+1).eval x.length) = out := by sorry

end FacilityIncompatibilities.UniformMatroid.LS
