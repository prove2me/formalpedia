-- Prove2me | Theorems.hex_1d.hex_91.Thm_GlobalTheory_FlatLimit_limVal
-- name    : GlobalTheory.FlatLimit.limVal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T08:53:46.340808+00:00
-- url     : https://prove2.me/theorems/1d91380e-56cb-5fee-adae-b0268488e88b
-- title:
--   Flat Limit: lim Val
-- statement:
--   The Flat Limit construction uses the lim Val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TendstoArithmeticDegreeFlagHomogeneous.lean#L21-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TendstoArithmeticDegreeFlagHomogeneous.lean#L21-L93

import Mathlib
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_fe.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeAndArithmeticCompatibilityStatement
import Definitions.hex_00.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeMixedLinearRootStatement
import Definitions.hex_3d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneousMemSpanLinearRootsStatement
import Definitions.hex_5a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothGreenPotentialWeightStatement
import Definitions.hex_b5.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothBoundaryPotentialStatement
import Definitions.hex_42.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralConstantFlagDegreeStatement
import Definitions.hex_aa.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoMixedIntegralBoundaryStatement
import Definitions.hex_dd.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoArithmeticDegreeFlagHomogeneous
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
set_option autoImplicit false
open GlobalTheory GlobalTheory.FlatLimit
open Filter Topology MvPolynomial

theorem GlobalTheory.FlatLimit.limVal : GlobalTheory.CovTop.HypothesesXH → Hypotheses2 → HypothesesH → GlobalTheory.Published.ScholzeWeinsteinB → OnObj fun D O A _ _ _ =>
    ∀ B : ℝ, 2 ≤ B → ∀ (τ : D.what₂.Tau) (Q : GlobalTheory.FlagPoly.Pol D.what₂.Tau O.Y.N),
      Q.IsHomogeneous (Formalism.MainNotions.WeightThresholdDefs.dimY O.Y) →
      Filter.Tendsto (fun R => O.Y.arDeg (GlobalTheory.FlagAr.setB O.Y B) R (GlobalTheory.FlagPoly.pSum τ 1 * Q) -
        ∑ c, O.Y.htDetT B c τ * (A.w c * Formalism.DegreeFormula.degFl D.what₂.Tau O.Y.N Q)) Filter.atTop (nhds 0) := by sorry
