-- Prove2me | Theorems.hex_08.hex_b7.Thm_OptCorrEqEFG_encode_qbf_game
-- name    : OptCorrEqEFG.encode_qbf_game
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:57:30.129742+00:00
-- url     : https://prove2.me/theorems/08b746e5-a6f7-5648-bf49-afea9a41668f
-- title:
--   Polynomial-time flat encoding of the QBF game
-- statement:
--   For every encoded closed prenex CNF $Q$, form its negation $\Phi$ in DNF, adding an unused variable and a contradictory term. There is a polynomial-time constructor producing the valid flat threshold instance
--   $$ (G_\Phi,\omega_\Phi,1). $$
--   Here the chance root chooses among the Compatibility, Knowledge, and Doubt gadgets, and the objective reads the distinguished player's payoff. The output may use any numbering of the nodes that preserves the labelled game tree. Polynomial time is measured from the explicit CNF code to the binary game code.
--
--   This isolates the construction and serialization of the finite game from the strategic argument establishing its NFCE incentives.
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, https://arxiv.org/abs/2507.11509v2, Section 3, pp. 10–12 and Appendix C.1, pp. 27–29. For CNF duality see Eriksson et al., Backdoors for Quantified Boolean Formulas, proof of Lemma 5.4.

import Definitions.hex_77.hex_97.Def_OptCorrEqEFG_QBFDualThreshold

theorem OptCorrEqEFG.encode_qbf_game :
    ∃ f : QBFBackdoor.CNFInst → OptCorrEqEFG.ThrInst,
      Nonempty (Turing.TM2ComputableInPolyTime QBFBackdoor.encCNF
        (fun x : OptCorrEqEFG.ThrInst => x.val.encBool) f) ∧
      ∀ x, (OptCorrEqEFG.dualGameFormula x).Represents (f x) := by sorry
