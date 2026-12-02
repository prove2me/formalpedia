-- Prove2me | Theorems.hex_36.hex_21.Thm_HodgeComputer_FourPlusTwoResidual_Proof_normContactSeed_H0_deg65
-- name    : HodgeComputer.FourPlusTwoResidual.Proof.normContactSeed_H0_deg65
-- status  : Proved
-- author  : @benediamond
-- created : 2026-12-02T15:55:51.986137+00:00
-- url     : https://prove2.me/theorems/362196ee-23e5-52cf-9ba8-3ce96e7452a2
-- title:
--   HodgeComputer lemma: normContactSeed H0 deg65
-- statement:
--   Formal theorem `HodgeComputer.FourPlusTwoResidual.Proof.normContactSeed_H0_deg65` in the `four-plus-two-residual` algebraic Čech–de Rham and Gauss–Manin Hodge certificate proof.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptNormContactSeed.lean

import Definitions.hex_04.hex_08.Def_HodgeComputerFPT_NormContactSeed

open scoped BigOperators

theorem HodgeComputer.FourPlusTwoResidual.Proof.normContactSeed_H0_deg65 {K : Type*} [Field K] [CharZero K]
    (e : FptMonomials.Exp) (he : e 0 + e 1 + e 2 + e 3 = 65) :
    ∃ q : Fin 4 → MvPolynomial (Fin 4) K,
      (∀ j, (q j).IsHomogeneous (65 - FptNormContactSeed.degs_H0 j)) ∧
      MvPolynomial.monomial e (1 : K) =
        ∑ j : Fin 4, q j * MvPolynomial.map (Int.castRingHom K) (FptNormContactSeed.gensZ_H0 j) := by
  sorry
