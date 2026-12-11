-- Prove2me | Theorems.hex_48.hex_be.Thm_GlobalTheory_LogKSDiv_LocSpan_sum_apply
-- name    : GlobalTheory.LogKSDiv.LocSpan.sum_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T16:37:09.87703+00:00
-- url     : https://prove2.me/theorems/48be3329-414b-5b4b-b6b4-05ef249c255a
-- title:
--   Loc Span: sum apply
-- statement:
--   The Loc Span construction uses the sum apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanLogDerGerms.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanLogDerGerms.lean#L36-L39

import Definitions.hex_d9.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapCompStalkAlg
import Definitions.hex_84.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanLogDerGerms
import Theorems.hex_11.hex_a9.Thm_GlobalTheory_Ex_OneGen_ThG_move
import Theorems.hex_c5.hex_4e.Thm_GlobalTheory_ZH_TwSec_Fam_move

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS GlobalTheory.CovTop GlobalTheory.HSApp GlobalTheory.Cartier
open GlobalTheory.AllWt (Psi wtOf cuspOn cuspW secZ ptF LiesOn)
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.CompHt (hodgeWt)
open GlobalTheory.LevDesc (TypeFrame grpHR grpGHR levDet secRing move)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut)
open GlobalTheory.OrbitSep
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogKSDiv GlobalTheory.LogKSDiv.LocSpan

theorem GlobalTheory.LogKSDiv.LocSpan.sum_apply {k R M : Type} [CommRing k] [CommRing R] [AddCommGroup M] [Algebra k R] [Module R M] [Module k M]
    {n : ℕ} (f : Fin n → Derivation k R M) (x : R) : (∑ j, f j) x = ∑ j, f j x := by sorry
