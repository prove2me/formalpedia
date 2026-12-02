-- Prove2me | Theorems.hex_34.hex_14.Thm_KKP_connected_counterexample_family
-- name    : KKP.connected_counterexample_family
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T12:01:21.631352+00:00
-- url     : https://prove2.me/theorems/3414a0f0-af32-5e61-bd1d-6f67c40ebb31
-- title:
--   KKP: connected counterexample family
-- statement:
--   The complete graph, forbidden-subgraph, and ordered-spectrum certificate.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/Solution.lean#L9-L25
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/Solution.lean#L9-L25

module
public import Definitions.hex_1e.hex_bd.Def_KKP_SpectralWitness
public import Definitions.hex_a8.hex_e6.Def_KKPSpectral_Solution
set_option autoImplicit true
@[expose] public section
public section
open KKP

theorem KKP.connected_counterexample_family (s : ℕ) (hs : 3 ≤ s) :
    forbiddenGraph.chromaticNumber = 4 ∧
      (∃ i j : Fin 5, forbiddenGraph.Adj i j ∧
        (forbiddenGraph.deleteEdges {s(i, j)}).chromaticNumber < forbiddenGraph.chromaticNumber) ∧
      (bridgeGraph s).Connected ∧ forbiddenGraph.Free (bridgeGraph s) ∧
      (bridgeGraph s).edgeFinset.card = 3 * s ^ 2 + 7 ∧
      (656 * (s : ℝ) ^ 2 - 1366 * (s : ℝ) + 62) /
          (3 * (37 * (s : ℝ) - 1) ^ 2) ≤
        BN.lambda1 (bridgeGraph s) ^ 2 + BN.lambda2 (bridgeGraph s) ^ 2 -
          (4 / 3 : ℝ) * ((bridgeGraph s).edgeFinset.card : ℝ) ∧
      (4 / 3 : ℝ) * ((bridgeGraph s).edgeFinset.card : ℝ) <
        BN.lambda1 (bridgeGraph s) ^ 2 + BN.lambda2 (bridgeGraph s) ^ 2 := by sorry
