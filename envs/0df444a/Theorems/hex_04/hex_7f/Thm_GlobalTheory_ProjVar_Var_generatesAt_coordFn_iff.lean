-- Prove2me | Theorems.hex_04.hex_7f.Thm_GlobalTheory_ProjVar_Var_generatesAt_coordFn_iff
-- name    : GlobalTheory.ProjVar.Var.generatesAt_coordFn_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:37:51.868495+00:00
-- url     : https://prove2.me/theorems/047f7f84-cd88-5234-b7aa-d352f7616fdf
-- title:
--   Var: generates At coord Fn iff
-- statement:
--   The Var construction uses the generates At coord Fn iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MemRiemannRochSpaceIffRegularAtEverywhere.lean#L425-L428
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MemRiemannRochSpaceIffRegularAtEverywhere.lean#L425-L428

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
open ProjSpace
variable {i : Fin (Y.N + 1)} (hi : Y.ι (genericPoint Y.X) ∈ chart F Y.N i)

theorem GlobalTheory.ProjVar.Var.generatesAt_coordFn_iff (j : Fin (Y.N + 1)) (y : Y.X) :
    (Y.hyp hi).GeneratesAt y (Y.coordFn hi j) ↔ Y.ι y ∈ chart F Y.N j := by sorry
