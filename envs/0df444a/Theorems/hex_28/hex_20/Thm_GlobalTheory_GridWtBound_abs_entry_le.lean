-- Prove2me | Theorems.hex_28.hex_20.Thm_GlobalTheory_GridWtBound_abs_entry_le
-- name    : GlobalTheory.GridWtBound.abs_entry_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T17:46:47.882488+00:00
-- url     : https://prove2.me/theorems/2820c33d-0b54-58d7-a8b4-7e46b8266ad1
-- title:
--   Grid Wt Bound: abs entry le
-- statement:
--   The Grid Wt Bound construction uses the abs entry le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NatWDualWtOfLe.lean#L61-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NatWDualWtOfLe.lean#L61-L151

import Definitions.hex_d9.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopDlNonneg
import Definitions.hex_2a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationDenominatorsAndHostFieldSizes
import Definitions.hex_28.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteKernelNodeRankLeTotalRank
import Definitions.hex_2e.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatWDualWtOfLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
open Formalism.DivisionValues (vw lw)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SignedHC
open GlobalTheory GlobalTheory.GridWtBound
variable {D : D7}

theorem GlobalTheory.GridWtBound.abs_entry_le (large₂ : SizeData₂ D) (hs : GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup.SizeRows large₂) (i : ℕ) (hi : i < D.R.m) (τ : D.what₂.Tau) :
    ∀ x ∈ entries (parV D 1 (i + 1) D.R.m τ), |(x : ℝ)| ≤ 14 * large₂.sc.b := by sorry
