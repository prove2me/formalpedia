-- Prove2me | Theorems.hex_44.hex_8b.Thm_GlobalTheory_SecPoint_range_mul_step
-- name    : GlobalTheory.SecPoint.range_mul_step
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:18:12.842172+00:00
-- url     : https://prove2.me/theorems/448bafc6-6e97-501c-8442-5623a1995d3f
-- title:
--   Sec Point: range mul step
-- statement:
--   The Sec Point construction uses the range mul step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/RangeMulStep.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/RangeMulStep.lean#L23-L29

import Mathlib
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocRingPf
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
import Definitions.hex_1e.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_PtOfSPf
import Definitions.hex_86.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_SecPtRed
import Definitions.hex_e3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RangeMulStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.T0
open GlobalTheory GlobalTheory.SecPoint
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO))
  (N : ℕ) {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)

theorem GlobalTheory.SecPoint.range_mul_step {m : ℕ} {x y : X.Forms} (hx : x ∈ LinearMap.range (X.inc (addL (wt0 D j) wL m)))
    (hy : y ∈ LinearMap.range (X.inc wL)) : x * y ∈ LinearMap.range (X.inc (addL (wt0 D j) wL (m + 1))) := by sorry
