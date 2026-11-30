-- Prove2me | Theorems.hex_2b.hex_87.Thm_PositivityTheory_Xgp_GenFam_inv_mem
-- name    : PositivityTheory.Xgp.GenFam.inv_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:57:04.505363+00:00
-- url     : https://prove2.me/theorems/2b87bf90-abde-541c-ac40-b7cbaa4d63da
-- title:
--   Gen Fam: inv mem
-- statement:
--   The Gen Fam construction uses the inv mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/AdjoinLow.lean#L46-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/AdjoinLow.lean#L46-L59

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_e5.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenUIsGenFam
import Definitions.hex_a0.hex_63.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_AdjoinLow
import Theorems.hex_8a.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_CoordModel_inv_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX.GenFl
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.GenFam
variable {G : Type} [Field G] {S : Type} {r : S → ℕ}
variable {Ω : Type} [Field Ω] [Algebra Ω G]

theorem PositivityTheory.Xgp.GenFam.inv_mem {n : ℕ} (F : IntermediateField Ω G) (M : Matrix (Fin n) (Fin n) G) (hd : IsUnit M.det)
    (h : ∀ a b, M a b ∈ F) (a b : Fin n) : M⁻¹ a b ∈ F := by sorry
