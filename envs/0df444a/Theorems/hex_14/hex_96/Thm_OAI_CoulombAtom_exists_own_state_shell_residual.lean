-- Prove2me | Theorems.hex_14.hex_96.Thm_OAI_CoulombAtom_exists_own_state_shell_residual
-- name    : OAI.CoulombAtom.exists_own_state_shell_residual
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-28T05:32:12.671715+00:00
-- url     : https://prove2.me/theorems/1496da97-b813-499e-8ea1-87f46b4b6970
-- title:
--   OAI.CoulombAtom.exists_own_state_shell_residual: intermediate lemma from OpenAI, Generalized ionization energies for full Coulomb atoms (result family 263)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.CoulombAtom.generalized_ionization`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Generalized ionization energies for full Coulomb atoms (result family 263)*, OpenAI Math Release, September 24, 2026, result family 263, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.CoulombAtom.exists_own_state_shell_residual` of [lean/OAI/Analysis/CoulombIonization/Variational/OwnStateResidual.lean](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Analysis/CoulombIonization/Variational/OwnStateResidual.lean) at commit adc7f12, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.CoulombAtom`, with `open MeasureTheory Filter`, `open scoped BigOperators InnerProductSpace`):
--
--   ```lean
--   lemma exists_own_state_shell_residual {Z lam r v : ℝ} {N : ℕ}
--       (hZ : 0 ≤ Z) (hr : 0 < r) (_hv : 0 < v)
--       (hN : PriceMinimizes (energy Z) lam N) (K : ℕ) (p₀ : Fin (K+1) → ℝ)
--       (h₀ : ∀ j, 0 < p₀ j) :
--       ∃ (F : fermionGraph N) (η : ℝ),
--         OwnProbabilityTailTiltState Z lam r K p₀ 1 F ∧ 0 ≤ η ∧ SmallSectorResidual Z η F ∧
--         η*(‖sectorExcessOperator Z N‖*shellGraphConstant N v*
--           (4*(|energy Z N|+(N:ℝ)*Z^2+2))) ≤ 1^2
--   ```
--
--   **Definitions.** The statement is written with `OAI.CoulombAtom.SectorGraph`, `OAI.CoulombAtom.WeakGraphAmbient`, `OAI.CoulombAtom.fermionGraph`, `OAI.CoulombAtom.fermionGraph_normedSpace`, `OAI.CoulombAtom.sectorDirections`, `OAI.CoulombAtom.weakGraph` and `OAI.CoulombAtom.weakSectorGraph_normedAddCommGroup` (definitions bundle `OAIQ071C000` of this split); `OAI.CoulombAtom.PriceMinimizes` (definitions bundle `OAIQ071C001` of this split); `OAI.CoulombAtom.sectorExcessOperator` (definitions bundle `OAIQ071C004` of this split); `OAI.CoulombAtom.shellGraphConstant` (definitions bundle `OAIQ071C005` of this split); `OAI.CoulombAtom.OwnProbabilityTailTiltState` and `OAI.CoulombAtom.SmallSectorResidual` (definitions bundle `OAIQ071C010` of this split); `OAI.CoulombAtom.Configuration`, `OAI.CoulombAtom.Space`, `OAI.CoulombAtom.Spins` and `OAI.CoulombAtom.energy` (the published bundle `Def_CoulombIonization`).
--
--   **Used by.** The proof of `OAI.CoulombAtom.exists_own_state_exterior_number` of this split imports it.
-- source:
--   OpenAI, Generalized ionization energies for full Coulomb atoms (result family 263), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 263; paper: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Generalized-ionization-energies-for-full-Coulomb-atoms-September-24-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Analysis/CoulombIonization/Variational/OwnStateResidual.lean (declaration OAI.CoulombAtom.exists_own_state_shell_residual)

import Mathlib
import Definitions.hex_f2.hex_6d.Def_CoulombIonization
import Definitions.hex_69.hex_37.Def_OAIQ071C010

section

attribute [-instance] _root_.OAI.CoulombAtom.rotationMeasureHaar
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

open MeasureTheory Filter
open scoped BigOperators InnerProductSpace
noncomputable section
namespace CoulombAtom
attribute [local irreducible] graphComponent graphFormVector fermionGraph weakGraph
  fermionGraphValue formEnergy energy sectorExcessOperator

lemma exists_own_state_shell_residual {Z lam r v : ℝ} {N : ℕ}
    (hZ : 0 ≤ Z) (hr : 0 < r) (_hv : 0 < v)
    (hN : PriceMinimizes (energy Z) lam N) (K : ℕ) (p₀ : Fin (K+1) → ℝ)
    (h₀ : ∀ j, 0 < p₀ j) :
    ∃ (F : fermionGraph N) (η : ℝ),
      OwnProbabilityTailTiltState Z lam r K p₀ 1 F ∧ 0 ≤ η ∧ SmallSectorResidual Z η F ∧
      η*(‖sectorExcessOperator Z N‖*shellGraphConstant N v*
        (4*(|energy Z N|+(N:ℝ)*Z^2+2))) ≤ 1^2 := by
  sorry
end CoulombAtom

end

end OAI
end
