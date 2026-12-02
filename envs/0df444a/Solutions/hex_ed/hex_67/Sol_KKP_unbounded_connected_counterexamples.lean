-- Prove2me | solution 1 for KKP.unbounded_connected_counterexamples
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T12:07:30.094309+00:00
-- url     : https://prove2.me/submissions/2fcdea5f-31b1-4387-b8f5-baca52b9be1f

module
public import Definitions.hex_66.hex_84.Def_KKP_Witness
public import Definitions.hex_32.hex_c1.Def_KKP_Compression
public import Definitions.hex_ce.hex_53.Def_KKP_Certificate
public import Definitions.hex_1e.hex_bd.Def_KKP_SpectralWitness
public import Theorems.hex_c9.hex_6a.Thm_KKP_bridgeGraph_ordered_excess
public import Theorems.hex_dc.hex_85.Thm_KKP_bridgeGraph_connected
public import Theorems.hex_b8.hex_a9.Thm_KKP_bridgeGraph_edge_count
public import Theorems.hex_c8.hex_24.Thm_KKP_bridgeGraph_free


set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix
namespace KKP
theorem _root_.solution (B : ℕ) :
    ∃ s : ℕ, 3 ≤ s ∧ B ≤ (bridgeGraph s).edgeFinset.card ∧
      (bridgeGraph s).Connected ∧ forbiddenGraph.Free (bridgeGraph s) ∧
      (4 / 3 : ℝ) * ((bridgeGraph s).edgeFinset.card : ℝ) <
        BN.lambda1 (bridgeGraph s) ^ 2 + BN.lambda2 (bridgeGraph s) ^ 2 := by
  refine ⟨B + 3, by omega, ?_, bridgeGraph_connected _ (by omega), bridgeGraph_free _,
    bridgeGraph_ordered_excess _ (by omega)⟩
  rw [bridgeGraph_edge_count _ (by omega)]
  nlinarith [Nat.zero_le B, Nat.zero_le (B ^ 2)]
end KKP
