-- Prove2me | Theorems.hex_32.hex_ec.Thm_ssc_d1_group_ports
-- name    : ssc_d1_group_ports
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:26.538299+00:00
-- url     : https://prove2.me/theorems/32ec8087-6783-52bf-9598-0c8c1a0bced6
-- title:
--   Each coordinate group in a packed graph has at most six M over r retained ports
-- statement:
--   A fixed row symbol or column symbol occupies exactly one r-th of the label classes in any coordinate. With at most B edges in a class and at most three M total padded slots, a group has at most three M over r ports on either side, hence at most six M over r child edges.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Lemma D.3, real ports in a coordinate group. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_a3.hex_c3.Def_SscSlots

theorem ssc_d1_group_ports {a r M : ℕ} (colors : Fin M → Ssc.D1.Labels a r) (B : ℕ)
    (loadBound : ∀ label, (Finset.univ.filter (fun e => colors e = label)).card ≤ B)
    (padded : B*(r*r)^a ≤ 3*M) (i : Fin a) (symbol : Fin r) :
    let rows := (Finset.univ.filter (fun e => ((colors e) i).1 = symbol)).card
    let cols := (Finset.univ.filter (fun e => ((colors e) i).2 = symbol)).card
    rows*r ≤ 3*M ∧ cols*r ≤ 3*M ∧ (rows+cols)*r ≤ 6*M := by sorry
