-- Prove2me | solution 1 for QuantumSpreadPT.thm6_minkowski_gram_turan_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:04:04.014008+00:00
-- url     : https://prove2.me/submissions/bd7eaf75-69e4-42eb-aa46-e34bc89b93b6

import Definitions.hex_bd.hex_ac.Def_QuantumSpreadPhaseTransitionCore_9RJV71

open QuantumSpreadPT QuantumSpreadPT.ZG QuantumSpreadPT.ZQ

theorem solution :
    checkGramNegEigenspace 3 = true ∧
    checkGramNegEigenspace 4 = true ∧
    checkGramNegEigenspace 6 = true ∧
    (3 - 1 > 1 ∧ 4 - 1 > 2 ∧ 6 - 1 > 4) :=
  ⟨rfl, rfl, rfl, by decide⟩
