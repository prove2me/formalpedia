-- Prove2me | Theorems.hex_00.hex_c7.Thm_VHC_CutField_graph_field_projections
-- name    : VHC.CutField.graph_field_projections
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-03T20:44:32.298464+00:00
-- url     : https://prove2.me/theorems/00c73861-c048-588a-bc93-5b4aee701478
-- title:
--   Five Cook polynomial-time projections of an encoded graph-control instance
-- statement:
--   Each field of an encoded graph-control instance can be extracted in polynomial time in the Cook model. Arbitrary trailing input is allowed, and the machines halt in polynomial time even on malformed inputs.

import Definitions.hex_dc.hex_7d.Def_VHC_Elections

theorem VHC.CutField.graph_field_projections : ∃ a b c d e : List VHC.Sym → List VHC.Sym,
    CookPvsNP.PolyTimeComputable a ∧ CookPvsNP.PolyTimeComputable b ∧
    CookPvsNP.PolyTimeComputable c ∧ CookPvsNP.PolyTimeComputable d ∧ CookPvsNP.PolyTimeComputable e ∧
    ∀ (v u : List ℕ) (es : List (ℕ × ℕ)) (k p : ℕ) (z : List VHC.Sym),
      let w := VHC.Code.code (v,u,es,k,p) ++ z
      a w = VHC.Code.code v ∧ b w = VHC.Code.code u ∧ c w = VHC.Code.code es ∧
        d w = VHC.Code.code k ∧ e w = VHC.Code.code p := by sorry
