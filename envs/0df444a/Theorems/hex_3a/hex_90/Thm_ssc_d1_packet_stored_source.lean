-- Prove2me | Theorems.hex_3a.hex_90.Thm_ssc_d1_packet_stored_source
-- name    : ssc_d1_packet_stored_source
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:02.848324+00:00
-- url     : https://prove2.me/theorems/3a90820a-d1c8-52bf-b53c-38c1f523aa67
-- title:
--   Stored source powers use only the packet's port bits
-- statement:
--   A source row contains its integer exponent and the weights of a local column form. Reading it at any bit string yields the exact tile moment raised to the required power.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, source terms in a packet. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_a7.hex_95.Def_SscPacketStorage

theorem ssc_d1_packet_stored_source {K X R : Type} [Fintype K] [DecidableEq K] [CommRing R] {n a r p : ℕ}
    (L : Ssc.D1.TileLayout K n a r) (ops : Ssc.D1.RingCode X) (one : X) (read : X→R)
    (correct : ops.Correct read) (unit : read one=1) (scalar : ℕ→X) (numbers : ∀ j, read (scalar j)=(j:R))
    (g : Fin r) (k : K) (β : Ssc.D1.ModeCode (L.counts p) p) (m : L.PacketOutgoing p g k) (args : List Bool) :
    let row := L.storeSource ops scalar g k β m
    read (ops.power one (ops.formAt args row.2) row.1)=L.sourcePower (R:=R) g β (L.packetCode g k args) m.val := by sorry
