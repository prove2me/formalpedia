-- Prove2me | Theorems.hex_2e.hex_6e.Thm_ssc_d1_child_ports
-- name    : ssc_d1_child_ports
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:57:28.62001+00:00
-- url     : https://prove2.me/theorems/2e6e4cd5-ee49-590f-9f60-15497e914ee5
-- title:
--   Child edges, ordered retained ports, and packet degrees
-- statement:
--   Number the real row and column ports of one group into child edges. Each edge occurs once on the packet side, every packet has at most twice the slot count in incident edges, and the bit-assignment bijection preserves both sides' original ordered port lists.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D, child networks. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_f0.hex_22.Def_SscChildPorts

theorem ssc_d1_child_ports {K : Type} [Fintype K] [DecidableEq K] {n a r : ℕ} (L : Ssc.D1.TileLayout K n a r)
    (injective : Function.Injective L.place) (g : Fin r) :
    Function.Injective (L.childSlot g) ∧
    (∀ k, (L.packetPortList g k).length≤2*2^a) ∧
    (((List.finRange (Fintype.card K)).flatMap (fun k =>
      L.packetPortList g ((Fintype.equivFin K).symm k))).Perm (List.finRange (L.edgeCount g))) ∧
    ∀ (x : Fin (L.edgeCount g) → Bool) (ports : List (Fin n)),
      let code := L.childBits g x
      let bits := Ssc.D1.groupBits L.rowSide L.colSide g code
      (∀ h : ∀ e∈ports, L.rowSide e=g, (L.rowPortList g ports h).map x =
        ports.map (Ssc.D1.localBits L.rowSide g bits.1)) ∧
      (∀ h : ∀ e∈ports, L.colSide e=g, (L.colPortList g ports h).map x =
        ports.map (Ssc.D1.localBits L.colSide g bits.2)) := by sorry
