-- Prove2me | Theorems.hex_21.hex_cc.Thm_SchaeferGraphRamsey_arrowing_in_pi2
-- name    : SchaeferGraphRamsey.arrowing_in_pi2
-- status  : Proved
-- author  : @LG
-- created : 2026-12-04T22:34:48.790439+00:00
-- url     : https://prove2.me/theorems/21cceadd-8281-566f-8a95-ee725a5c4894
-- title:
--   Arrowing is in $\Pi_2^p$
-- statement:
--   The language of adjacency-matrix encodings of finite graph triples $(F,G,H)$ for which every symmetric red-blue colouring of $F$ contains either a red edge-preserving copy of $G$ or a blue edge-preserving copy of $H$ belongs to $\Pi_2^p$.
-- source:
--   Schaefer, §4, Theorem 4.1 (membership half), https://doi.org/10.1006/jcss.2000.1729

import Mathlib
import Definitions.hex_59.hex_d6.Def_SchaeferGraphRamsey_Core
import Definitions.hex_4a.hex_35.Def_SchaeferGraphRamsey_Pi2P
namespace SchaeferGraphRamsey
theorem arrowing_in_pi2 : arrowingLanguage ∈ Pi2P GraphSymbol := by sorry
end SchaeferGraphRamsey
