-- Prove2me | Theorems.hex_22.hex_7b.Thm_GlobalTheory_CovHt_Link_htLog_sum
-- name    : GlobalTheory.CovHt.Link.htLog_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:32:19.760234+00:00
-- url     : https://prove2.me/theorems/227b5b2f-71e6-57e1-a590-8a58ecd51814
-- title:
--   Link: ht Log sum
-- statement:
--   The Link construction uses the ht Log sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightLogSumAndPrimeBound.lean#L34-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightLogSumAndPrimeBound.lean#L34-L72

import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_1e.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightLogSumAndPrimeBound
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link

theorem GlobalTheory.CovHt.Link.htLog_sum : ∀ (D : D7) (A : Amb D) (κ : Lv A) (B : ℝ), (Function.support (htLog κ B)).Finite ∧ ∑ᶠ v, htLog κ B v = (Module.finrank ℚ D.what₂.LL : ℝ) * htCost κ.l B ∧ ∀ v, 0 ≤ htLog κ B v ∧ ∀ p ∈ htPrimes κ.l B, -Real.log (NumberField.HeightOneSpectrum.adicAbv D.what₂.LL v (p : D.what₂.LL)) * htEx D.host.E p ≤ htLog κ B v := by sorry
