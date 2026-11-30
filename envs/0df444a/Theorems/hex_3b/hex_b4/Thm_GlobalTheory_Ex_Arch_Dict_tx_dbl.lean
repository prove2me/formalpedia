-- Prove2me | Theorems.hex_3b.hex_b4.Thm_GlobalTheory_Ex_Arch_Dict_tx_dbl
-- name    : GlobalTheory.Ex.Arch.Dict.tx_dbl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:07:05.155212+00:00
-- url     : https://prove2.me/theorems/3bb4e3fb-2d2e-528b-a3e9-0a45e67c6a95
-- title:
--   Dict: tx dbl
-- statement:
--   The Dict construction uses the tx dbl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TxStOfPtSt.lean#L24-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TxStOfPtSt.lean#L24-L32

import Mathlib
import Definitions.hex_8e.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ReframeSt
import Definitions.hex_af.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistTerms
import Definitions.hex_bf.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TxStOfPtSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Arch
variable {O : Type} [CommRing O] [StarRing O] {N : NumD ℂ} {B : AnArc O}
open GlobalTheory.Ex.Arch.Dict
variable (d : Dict N B)

theorem GlobalTheory.Ex.Arch.Dict.tx_dbl (x : Fin B.gB → ℂ) : dbl N.θ N.σ (d.ex x) * d.fr (x + x) = d.fr x ^ 4 := by sorry
