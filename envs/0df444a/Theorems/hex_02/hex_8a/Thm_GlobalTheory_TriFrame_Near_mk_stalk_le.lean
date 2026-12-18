-- Prove2me | Theorems.hex_02.hex_8a.Thm_GlobalTheory_TriFrame_Near_mk_stalk_le
-- name    : GlobalTheory.TriFrame.Near.mk_stalk_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T00:01:15.093732+00:00
-- url     : https://prove2.me/theorems/028aa0af-ccc2-52c8-ae1e-d9275492428c
-- title:
--   Near: mk stalk le
-- statement:
--   The Near construction uses the mk stalk le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixIntegralityFromCompletePoints.lean#L33-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixIntegralityFromCompletePoints.lean#L33-L44

import Mathlib
import Definitions.hex_6b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTriSelf
import Definitions.hex_f4.hex_66.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsChartOfMaximal
import Definitions.hex_b8.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DividesOfNormBoundedPoints
import Definitions.hex_eb.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationBoundMatrixEntriesStatement
import Definitions.hex_ea.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSphericallyCompleteEmbeddingStatement
import Definitions.hex_27.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixIntegralityFromCompletePoints
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk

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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.Vert GlobalTheory.TriFrame GlobalTheory.FlagCell
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory GlobalTheory.TriFrame GlobalTheory.TriFrame.Near

theorem GlobalTheory.TriFrame.Near.mk_stalk_le {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (B : Vert.Model O)
    (hc : Cardinal.mk O ≤ Cardinal.continuum) (x : B.X) :
    Cardinal.mk (B.X.presheaf.stalk x) ≤ Cardinal.continuum := by sorry
