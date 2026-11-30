-- Prove2me | Theorems.hex_37.hex_64.Thm_P2M_Formalism_L2_Pj_CurveModel_coe_smul__06d79318fbef
-- name    : P2M_Formalism_L2_Pj_CurveModel_coe_smul__06d79318fbef
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:59:37.011593+00:00
-- url     : https://prove2.me/theorems/37644c47-2a79-4e89-8e02-bf3923212d3a
-- title:
--   P2 M Formalism L2 Pj Curve Model coe smul  06d79318fbef: P2 M Formalism L2 Pj Curve Model coe smul  06d79318fbef
-- statement:
--   The P2 M Formalism L2 Pj Curve Model coe smul  06d79318fbef construction uses the P2 M Formalism L2 Pj Curve Model coe smul  06d79318fbef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/CurveSec.lean#L58-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/CurveSec.lean#L58-L60

import Definitions.hex_98.hex_68.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftCurveSt
import Definitions.hex_54.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_RCurveAlg
import Definitions.hex_b7.hex_14.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveSec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {E : PtExt X} {hM : IntAtExt X E}
  {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData (xplus X E hM) ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)} {g0 : B.Cusp j wF}
open Formalism.L2.Pj.CurveModel
variable (M : CurveModel G la g0)

theorem P2M_Formalism_L2_Pj_CurveModel_coe_smul__06d79318fbef (b : ↥(Frac0 (xplus X E hM) la G.w)) (n : ↥(HK (xplus X E hM) la G.w wF)) : ((b • n : ↥(HK (xplus X E hM) la G.w wF)) : Lw (xplus X E hM) la G.w) = (b : Lw (xplus X E hM) la G.w) * (n : Lw (xplus X E hM) la G.w) := by sorry

alias «Formalism».«L2».«Pj».«CurveModel».«coe_smul'» := P2M_Formalism_L2_Pj_CurveModel_coe_smul__06d79318fbef
