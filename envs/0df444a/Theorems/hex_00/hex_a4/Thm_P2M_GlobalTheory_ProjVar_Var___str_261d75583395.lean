-- Prove2me | Theorems.hex_00.hex_a4.Thm_P2M_GlobalTheory_ProjVar_Var___str_261d75583395
-- name    : P2M_GlobalTheory_ProjVar_Var___str_261d75583395
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:38:21.137591+00:00
-- url     : https://prove2.me/theorems/00a41fb2-2c59-5985-a65a-526f09645eb5
-- title:
--   P2 M Global Theory Proj Var Var   str 261d75583395: P2 M Global Theory Proj Var Var   str 261d75583395
-- statement:
--   The P2 M Global Theory Proj Var Var   str 261d75583395 construction uses the P2 M Global Theory Proj Var Var   str 261d75583395 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MemRiemannRochSpaceIffRegularAtEverywhere.lean#L38-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MemRiemannRochSpaceIffRegularAtEverywhere.lean#L38-L38

import Mathlib
import Definitions.hex_a2.hex_df.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContractsOfConstant
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.CechPic GlobalTheory.Adelic GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.QCoh
open GlobalTheory GlobalTheory.ProjVar
open GlobalTheory.ProjVar.Var
variable {F : Type} [Field F] (Y : Var F)

theorem P2M_GlobalTheory_ProjVar_Var___str_261d75583395 : Y.ι ≫ PSpace.str F Y.N = Y.str := by sorry

alias «GlobalTheory».«ProjVar».«Var».«ι_str» := P2M_GlobalTheory_ProjVar_Var___str_261d75583395
