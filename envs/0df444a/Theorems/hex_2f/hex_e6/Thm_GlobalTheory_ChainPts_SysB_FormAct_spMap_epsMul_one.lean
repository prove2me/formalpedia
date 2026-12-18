-- Prove2me | Theorems.hex_2f.hex_e6.Thm_GlobalTheory_ChainPts_SysB_FormAct_spMap_epsMul_one
-- name    : GlobalTheory.ChainPts.SysB.FormAct.spMap_epsMul_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T00:42:01.419662+00:00
-- url     : https://prove2.me/theorems/2fe62c6a-9bf1-5be2-b06d-20c141fbb4a3
-- title:
--   Form Act: sp Map eps Mul one
-- statement:
--   The Form Act construction uses the sp Map eps Mul one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpMapEpsMulOne.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpMapEpsMulOne.lean#L34-L37

import Mathlib
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
import Definitions.hex_b1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaMapStatement
import Definitions.hex_74.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfIsGrpPullback
import Definitions.hex_80.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpMapEpsMulOne
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM resM_resM resM_smul app_resM)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.OmegaHT (crd ToOpen)
open GlobalTheory.FieldPtGlue GlobalTheory.ShFam.Pad.Pull GlobalTheory.LieMet
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.SysB GlobalTheory.ChainPts.SysB.FormAct

theorem GlobalTheory.ChainPts.SysB.FormAct.spMap_epsMul_one (k : Type) [CommRing k] : spMap (epsMul (1 : k)) = 𝟙 _ := by sorry
