-- Prove2me | Theorems.hex_40.hex_3d.Thm_GlobalTheory_NormMulUniv_eSec_hom
-- name    : GlobalTheory.NormMulUniv.eSec_hom
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:48:12.422793+00:00
-- url     : https://prove2.me/theorems/403dc352-ff63-4256-ac49-f5ad2bb99026
-- title:
--   Norm Mul Univ: e Sec hom
-- statement:
--   The Norm Mul Univ construction uses the e Sec hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/UniversalNormalisedMulByNatPullbackIso.lean#L30-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/UniversalNormalisedMulByNatPullbackIso.lean#L30-L30

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_22.hex_29.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsLocallyNoetherian
import Definitions.hex_06.hex_be.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalNormalisedMulByNatPullbackIso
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.NormMulUniv
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left}

theorem GlobalTheory.NormMulUniv.eSec_hom : eSec A ≫ A.hom = 𝟙 S := by sorry
