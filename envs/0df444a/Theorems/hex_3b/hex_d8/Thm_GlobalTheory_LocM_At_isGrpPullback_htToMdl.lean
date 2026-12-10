-- Prove2me | Theorems.hex_3b.hex_d8.Thm_GlobalTheory_LocM_At_isGrpPullback_htToMdl
-- name    : GlobalTheory.LocM.At.isGrpPullback_htToMdl
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T10:47:22.414247+00:00
-- url     : https://prove2.me/theorems/3bd8c246-9523-5cbf-9a80-26dcf29d4825
-- title:
--   At: is Grp Pullback ht To Mdl
-- statement:
--   The At construction uses the is Grp Pullback ht To Mdl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PairVEqZeroOfMemLieSpan.lean#L84-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PairVEqZeroOfMemLieSpan.lean#L84-L88

import Mathlib
import Definitions.hex_89.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsGrpPullbackAbVarModel
import Definitions.hex_5f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PairVEqZeroOfMemLieSpan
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
open CategoryTheory Limits AlgebraicGeometry NumberField
open scoped TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EigenSplit GlobalTheory.HTLat GlobalTheory.ShFam Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory GlobalTheory.LocM
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {p : ℕ}
open GlobalTheory.LocM.At
variable (ct : At S κ p)

theorem GlobalTheory.LocM.At.isGrpPullback_htToMdl {Z : ct.Mdl} (y : ct.Pt Z) : letI : Fact p.Prime := ⟨ct.hp⟩; letI := A.H.starRing
    IsGrpPullback (ct.htPt y).G Z.t.G y.z (ct.htToMdl y) := by sorry
