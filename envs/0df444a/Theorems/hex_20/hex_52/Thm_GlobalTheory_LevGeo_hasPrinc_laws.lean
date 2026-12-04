-- Prove2me | Theorems.hex_20.hex_52.Thm_GlobalTheory_LevGeo_hasPrinc_laws
-- name    : GlobalTheory.LevGeo.hasPrinc_laws
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:37:01.193479+00:00
-- url     : https://prove2.me/theorems/2052c897-3e2d-5a1e-ac05-d3edfa43743e
-- title:
--   Lev Geo: has Princ laws
-- statement:
--   The Lev Geo construction uses the has Princ laws property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrincipalLevelArithmeticGroupsContainCongruence.lean#L16-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrincipalLevelArithmeticGroupsContainCongruence.lean#L16-L29

import Mathlib
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_b3.hex_05.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MeanLogSupNormLowerBoundCmFrameNonvanishingStatement
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_b8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CoreArithmeticGroupContainsPrincipalCongruence
import Definitions.hex_12.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_UnfGroupContainsCongruenceUptoRootsOfUnity
import Definitions.hex_71.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalLevelArithmeticGroupsContainCongruence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.AllWt GlobalTheory.LevGeo
open scoped ENNReal
open GlobalTheory GlobalTheory.LevGeo
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.LevGeo.hasPrinc_laws : ∀ (D : D7) (j : ℕ) (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E) (Dw : Datum H) (l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ D.R.r) (dict : ∀ σ : c.F →+* ℂ, GA D (D.sp.W j) → Σ k, Frame ((U σ).X k).Ψ D.R.r), Laws D j Xo c U dict → ∀ σ, GoodEmb c σ → GlobalTheory.FrameNorm.HasPrinc (Formalism.L2.PjFree.Unf.ofPj (U σ)) l.M := by sorry
