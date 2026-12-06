-- Prove2me | Theorems.hex_19.hex_e1.Thm_GlobalTheory_RawThetaSup_exists_small_inv_AA
-- name    : GlobalTheory.RawThetaSup.exists_small_inv_AA
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:03:53.773871+00:00
-- url     : https://prove2.me/theorems/19e138d6-dacc-5068-b852-8b26a7e7bc87
-- title:
--   Raw Theta Sup: exists small inv AA
-- statement:
--   The Raw Theta Sup construction uses the exists small inv AA property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstMinAtHalfMax.lean#L82-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstMinAtHalfMax.lean#L82-L96

import Mathlib
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_38.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSelfDualDataTransvectionPrincipalLevel
import Definitions.hex_2d.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedFrameSumPositive
import Definitions.hex_74.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaxBoundPf
import Definitions.hex_d3.hex_dc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FinrankRieszBounds
import Definitions.hex_fc.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantConjugateTransfer
import Definitions.hex_e7.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_FirstMinimumInvariantContinuousPos
import Definitions.hex_d3.hex_b0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_SupAtUnit
import Definitions.hex_85.hex_54.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UnitaryDatumNumbersForSupBounds
import Definitions.hex_b4.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstMinAtHalfMax
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.LevGeo
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.RawThetaSup

theorem GlobalTheory.RawThetaSup.exists_small_inv_AA (D : D7) : ∃ b : D.host.E, b ≠ 0 ∧ (∀ a ∈ D.host.AA, IsIntegral ℤ (b * a)) ∧
    ∀ τ : D.host.E →+* ℂ, ‖τ b‖ ^ 2 ≤ xiR D * rdE D.host.E ^ 2 := by sorry
