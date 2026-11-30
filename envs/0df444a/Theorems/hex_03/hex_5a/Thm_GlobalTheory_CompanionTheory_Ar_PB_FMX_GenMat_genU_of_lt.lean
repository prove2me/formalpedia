-- Prove2me | Theorems.hex_03.hex_5a.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_GenMat_genU_of_lt
-- name    : GlobalTheory.CompanionTheory.Ar.PB.FMX.GenMat.genU_of_lt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:11:24.698372+00:00
-- url     : https://prove2.me/theorems/035a7090-baae-47b7-bc2e-1e5f3828d870
-- title:
--   Gen Mat: gen U of lt
-- statement:
--   The Gen Mat construction uses the gen U of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/GMatIsGenericFlag.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/GMatIsGenericFlag.lean#L19-L20

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_7e.hex_34.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GMatIsGenericFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.GenMat
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
variable (Ω : Type) [Field Ω] {S : Type} (r : S → ℕ) (s : S)

theorem GlobalTheory.CompanionTheory.Ar.PB.FMX.GenMat.genU_of_lt {a b : Fin (r s)} (h : a < b) : genU Ω r s a b = 0 := by sorry
