-- Prove2me | Theorems.hex_18.hex_c2.Thm_Formalism_L2_Pj_QAt_FinPf_zpow_bound
-- name    : Formalism.L2.Pj.QAt.FinPf.zpow_bound
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:31:04.131534+00:00
-- url     : https://prove2.me/theorems/18c2dd35-06d3-579d-98f8-a3e59a73c31e
-- title:
--   Fin Pf: zpow bound
-- statement:
--   The Fin Pf construction uses the zpow bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ArchimedeanQuadraticData/FinitePlaceArcs/AlgebraMapArcSInjective.lean#L53-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ArchimedeanQuadraticData/FinitePlaceArcs/AlgebraMapArcSInjective.lean#L53-L73

import Definitions.hex_f9.hex_e2.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_FinitePlaceArcs_ExistsCoeffNormOne
import Definitions.hex_59.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_FinitePlaceArcs_BeSumPf
import Definitions.hex_d0.hex_c6.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_ArcLineFunctions_ArcSPin
import Definitions.hex_9c.hex_ff.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_FinCorePf
import Definitions.hex_ee.hex_e2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_BasisChangePf
import Definitions.hex_36.hex_0f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_FinitePlaceArcs_AlgebraMapArcSInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.QAt
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open scoped TensorProduct
open Formalism.L2.Pj.QAt.FinPf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}

theorem Formalism.L2.Pj.QAt.FinPf.zpow_bound {α : Type} (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (o vth : ℤ) (N d m : ℕ) (s : Finset α)
    (e : α → ℕ) (v : α → ℤ)
    (h : r ^ o ≤ (r ^ vth) ^ N * (∏ x ∈ s, (r ^ v x) ^ e x) * (r ^ (-(m : ℤ))) ^ d) :
    (N : ℝ) * vth + ∑ x ∈ s, (e x : ℝ) * v x - m * d ≤ o := by sorry
