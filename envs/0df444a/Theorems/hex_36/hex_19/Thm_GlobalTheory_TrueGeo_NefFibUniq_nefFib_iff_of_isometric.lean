-- Prove2me | Theorems.hex_36.hex_19.Thm_GlobalTheory_TrueGeo_NefFibUniq_nefFib_iff_of_isometric
-- name    : GlobalTheory.TrueGeo.NefFibUniq.nefFib_iff_of_isometric
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T19:01:13.391776+00:00
-- url     : https://prove2.me/theorems/36197877-78b5-50c5-bba7-0b02e566a07b
-- title:
--   Nef Fib Uniq: nef Fib iff of isometric
-- statement:
--   The Nef Fib Uniq construction uses the nef Fib iff of isometric property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NefFibOfInducedOfInduced.lean#L28-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NefFibOfInducedOfInduced.lean#L28-L38

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_c4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimLeOfIsAlgebraic
import Definitions.hex_99.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RatIsom
import Definitions.hex_b6.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalIsometryIsometric
import Definitions.hex_88.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPullback
import Definitions.hex_70.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPow
import Definitions.hex_17.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricShiftElement
import Definitions.hex_f3.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricDifferenceLog
import Definitions.hex_d1.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LogAbsoluteValueRational
import Definitions.hex_e4.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsElementHeightDifference
import Definitions.hex_9c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RatIsomOfInducedHermitianBundles
import Definitions.hex_b5.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibPowIffStatement
import Definitions.hex_07.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibPullbackStatement
import Definitions.hex_24.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfSurjectivePullbackStatement
import Definitions.hex_54.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfInducedOfInduced
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320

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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.HermIsom Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.NefFibUniq

theorem GlobalTheory.TrueGeo.NefFibUniq.nefFib_iff_of_isometric {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k} {L L' : HermLB p}
    (h : L.Isometric L') : ArInt.NefFib L ↔ ArInt.NefFib L' := by sorry
