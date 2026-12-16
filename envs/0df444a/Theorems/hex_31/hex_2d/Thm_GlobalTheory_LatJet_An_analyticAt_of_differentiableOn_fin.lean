-- Prove2me | Theorems.hex_31.hex_2d.Thm_GlobalTheory_LatJet_An_analyticAt_of_differentiableOn_fin
-- name    : GlobalTheory.LatJet.An.analyticAt_of_differentiableOn_fin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:39:23.313163+00:00
-- url     : https://prove2.me/theorems/312d48ae-44a8-58bf-8b37-28cdd0c1e2d4
-- title:
--   An: analytic At of differentiable On fin
-- statement:
--   The An construction uses the analytic At of differentiable On fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AnalyticAtOfDifferentiableOnFin.lean#L19-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AnalyticAtOfDifferentiableOnFin.lean#L19-L29

import Mathlib
import Definitions.hex_87.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_StepsNonvacuous
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_25.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticAtOfDifferentiableOnFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.LatVal GlobalTheory.LatJet GlobalTheory.LatJet.An GlobalTheory.RealMult
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (IsDefSum iterD polydisc)
open scoped Classical Topology
open GlobalTheory GlobalTheory.LatJet GlobalTheory.LatJet.An

theorem GlobalTheory.LatJet.An.analyticAt_of_differentiableOn_fin {I : Type} [Fintype I] {U : Set (I → ℂ)} (hU : IsOpen U)
    {f : (I → ℂ) → ℂ} (hf : DifferentiableOn ℂ f U) {z : I → ℂ} (hz : z ∈ U) : AnalyticAt ℂ f z := by sorry
