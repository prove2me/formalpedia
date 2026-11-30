-- Prove2me | Theorems.hex_3e.hex_da.Thm_PalomarZF207_gate_model_absorption
-- name    : PalomarZF207.gate_model_absorption
-- status  : Proved
-- author  : @fl-39
-- created : 2026-11-27T18:25:48.693036+00:00
-- url     : https://prove2.me/theorems/3eda8911-f557-4942-ac18-8c93f6c23a05
-- title:
--   GateModel absorption of ZF theorems into bounded Calculus $\mathcal{C}$
-- statement:
--   Using the inner-ZF `GateModel` construction $N_e = \mathrm{WF}_e / {\sim_e}$ at every empty marker $e$ of a model of `GateTheory` together with Henkin completeness for `GateTheory`: (1) every closed ZF theorem $\varphi$ absorbs into bounded Calculus $\mathcal{C}$ as $\mathrm{ProvCB}(\chi_0(\kappa(\varphi)))$; (2) $\mathrm{ProvCB}(\mathrm{Ic}(\chi_0(\kappa(\bot)), 1))$ since every model of `GateTheory` has an empty marker; and (3) $\mathrm{ProvCB}$ proves the distribution law $\chi_0(\kappa(\varphi \to \psi)) \to (\chi_0(\kappa(\varphi)) \to \chi_0(\kappa(\psi)))$ for all closed $\varphi, \psi$.
-- source:
--   J. Chang, Nonhalting and ZF-independence for a 207-state Turing machine (zf207.tex), Sections 5, 7 & 8 (Lemmas 7.2 & 8.1)

import Definitions.hex_eb.hex_f3.Def_palomar_zf207_zf
import Definitions.hex_ab.hex_6b.Def_palomar_zf207_calc
import Definitions.hex_25.hex_ed.Def_palomar_zf207_chi_gate

namespace PalomarZF207

theorem gate_model_absorption :
    (∀ φ : Formula, Closed φ → Provable φ →
      PalomarZF207ChiGate.ProvCB (PalomarZF207ChiGate.chi0 (PalomarZF207ChiGate.kappa φ))) ∧
    PalomarZF207ChiGate.ProvCB (PalomarZF207Calc.Ic (PalomarZF207ChiGate.chi0 (PalomarZF207ChiGate.kappa .bot)) 1) ∧
    (∀ φ ψ : Formula, Closed φ → Closed ψ →
      PalomarZF207ChiGate.ProvCB
        (PalomarZF207Calc.Ic
          (PalomarZF207ChiGate.chi0 (PalomarZF207ChiGate.kappa (.imp φ ψ)))
          (PalomarZF207Calc.Ic
            (PalomarZF207ChiGate.chi0 (PalomarZF207ChiGate.kappa φ))
            (PalomarZF207ChiGate.chi0 (PalomarZF207ChiGate.kappa ψ))))) := by sorry

end PalomarZF207
