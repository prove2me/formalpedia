-- Prove2me | Theorems.hex_00.hex_43.Thm_VHC_YoungControl_gateVertex_encoding_polytime
-- name    : VHC.YoungControl.gateVertex_encoding_polytime
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-03T20:41:53.151244+00:00
-- url     : https://prove2.me/theorems/004348af-29eb-575a-9e97-204199b64d29
-- title:
--   Polynomial-time extraction of the fresh vertex in the independent-set gate
-- statement:
--   A single polynomial-time Cook transducer on arbitrary input words computes the fresh vertex code whenever the input starts with two encoded vertex lists, independently of its suffix.

import Definitions.hex_1e.hex_6f.Def_VHC_IndependentMemberAdd

theorem VHC.YoungControl.gateVertex_encoding_polytime : ∃ f : List VHC.Sym → List VHC.Sym, CookPvsNP.PolyTimeComputable f ∧ ∀ (v u : List ℕ) (s : List VHC.Sym), f (VHC.Code.code v ++ (VHC.Code.code u ++ s)) = VHC.Code.code (VHC.YoungControl.gateVertex v u) := by sorry
