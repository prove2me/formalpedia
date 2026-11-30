-- Prove2me | Theorems.hex_10.hex_02.Thm_Formalism_L2_Pj_phi_unit_product_cusp_forms
-- name    : Formalism.L2.Pj.phi_unit_product_cusp_forms
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:33:17.116149+00:00
-- url     : https://prove2.me/theorems/10026ec3-6e93-5169-bb45-9fec3a767599
-- title:
--   Pj: phi unit product cusp forms
-- statement:
--   The Pj construction uses the phi unit product cusp forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/CurveUnit.lean#L87-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/CurveUnit.lean#L87-L97

import Definitions.hex_7e.hex_c8.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveComp
import Definitions.hex_cf.hex_69.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocalUnitReduction_IsUnitMkOfForallPrime
import Definitions.hex_f3.hex_dc.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveUnit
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps ReciprocityTheory.ChartRestriction.G.Geo.Tor TensorProduct
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {E : PtExt X}
  {hM : IntAtExt X E} {ka wL wF : WeightFamilies.Wt D j}

theorem Formalism.L2.Pj.phi_unit_product_cusp_forms (G : GlobalFamilyData (xplus X E hM) ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO))
    (g0 : B.Cusp j wF) {e : ℕ} {w' : WeightFamilies.Wt D j} (θ : B.Cusp j w') (hw : wadd wF w' = wsmul e wL)
    (Ω : Type) [Field Ω] [Algebra B.KO Ω] (gF : (xplus X E hM).Forms →ₐ[B.KO] Ω)
    (hg : gF (X.inc wF g0) ≠ 0) (hθ : gF (X.inc w' θ) ≠ 0) :
    IsUnit (phiZ (xplus X E hM) la G.N Ω gF G.w (u0 G la g0 θ hw)) := by sorry
