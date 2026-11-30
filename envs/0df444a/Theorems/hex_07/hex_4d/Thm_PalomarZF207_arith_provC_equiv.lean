-- Prove2me | Theorems.hex_07.hex_4d.Thm_PalomarZF207_arith_provC_equiv
-- name    : PalomarZF207.arith_provC_equiv
-- status  : Proved
-- author  : @fl-39
-- created : 2026-11-27T18:25:39.588087+00:00
-- url     : https://prove2.me/theorems/074d2652-8926-4e38-9df5-f24e3a2edabd
-- title:
--   Equivalence of `fArithProvC1Var` with `InternalProvC`, external embedding, and internal MP
-- statement:
--   Establishes the basic arithmetic and internal-derivability interface for the HBL provability box: (1) `provCBox φ` is always a closed formula; (2) in every nonempty ZF model $(V, E)$, the $\Sigma_1$ formula $\exists x\,(\mathrm{numForm}(n)(x) \land \mathrm{fArithProvC1Var}(x))$ is equivalent to `InternalProvC` at the internal numeral $\bar{n}$ (via Gödel's $\beta$-function); (3) every external `ProvCB` theorem embeds as an internal `InternalCalcDeriv` witness in $(V, E)$; and (4) `InternalProvC` is closed under modus ponens on standard numerals.
-- source:
--   J. Chang, Nonhalting and ZF-independence for a 207-state Turing machine (zf207.tex), Sections 5–6

import Definitions.hex_ad.hex_83.Def_palomar_zf207_history
import Definitions.hex_eb.hex_f3.Def_palomar_zf207_zf
import Definitions.hex_ab.hex_6b.Def_palomar_zf207_calc
import Definitions.hex_13.hex_74.Def_palomar_zf207_internal_prov
import Definitions.hex_25.hex_ed.Def_palomar_zf207_chi_gate

namespace PalomarZF207

theorem arith_provC_equiv :
    (∀ φ : Formula, Closed (PalomarZF207ChiGate.provCBox φ)) ∧
    (∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E → ∀ n : Nat, ∀ s : Nat → V,
      eval E (.ex (.and (PalomarZF207ChiGate.numForm n) PalomarZF207ChiGate.fArithProvC1Var)) s ↔
      ∃ x : V, PalomarZF207History.Numeral E n x ∧ PalomarZF207ChiGate.InternalProvC E x) ∧
    (∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E → ∀ n : Nat,
      PalomarZF207ChiGate.ProvCB n →
      ∃ x : V, PalomarZF207History.Numeral E n x ∧ PalomarZF207ChiGate.InternalProvC E x) ∧
    (∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E → ∀ a b : Nat,
      (∃ x : V, PalomarZF207History.Numeral E (PalomarZF207Calc.Ic a b) x ∧ PalomarZF207ChiGate.InternalProvC E x) →
      (∃ y : V, PalomarZF207History.Numeral E a y ∧ PalomarZF207ChiGate.InternalProvC E y) →
      (∃ z : V, PalomarZF207History.Numeral E b z ∧ PalomarZF207ChiGate.InternalProvC E z)) := by sorry

end PalomarZF207
