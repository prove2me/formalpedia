-- Prove2me | Theorems.hex_10.hex_e2.Thm_P2M_GlobalTheory_isAffineHom_nonzeroLocus___91e9f6f802dd
-- name    : P2M_GlobalTheory_isAffineHom_nonzeroLocus___91e9f6f802dd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:25:59.193399+00:00
-- url     : https://prove2.me/theorems/10e2da5e-a142-4384-828a-397a6a710cf9
-- title:
--   P2 M Global Theory is Affine Hom nonzero Locus   91e9f6f802dd: P2 M Global Theory is Affine Hom nonzero Locus   91e9f6f802dd
-- statement:
--   The P2 M Global Theory is Affine Hom nonzero Locus   91e9f6f802dd construction uses the P2 M Global Theory is Affine Hom nonzero Locus   91e9f6f802dd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/ExistsSecNonzeroLocusEqOfLbIso.lean#L116-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/ExistsSecNonzeroLocusEqOfLbIso.lean#L116-L128

import Mathlib
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_c8.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdIso
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {X Y Y' Z : Scheme.{0}}
open LBGerm
variable {M : LB Y}

theorem P2M_GlobalTheory_isAffineHom_nonzeroLocus___91e9f6f802dd (hM : M.IsLB) (s : M.Sec) : IsAffineHom (nonzeroLocus s).ι := by sorry

alias «GlobalTheory».«isAffineHom_nonzeroLocus_ι» := P2M_GlobalTheory_isAffineHom_nonzeroLocus___91e9f6f802dd
