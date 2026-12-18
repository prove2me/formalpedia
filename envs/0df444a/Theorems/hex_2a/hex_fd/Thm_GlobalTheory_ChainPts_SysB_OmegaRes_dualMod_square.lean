-- Prove2me | Theorems.hex_2a.hex_fd.Thm_GlobalTheory_ChainPts_SysB_OmegaRes_dualMod_square
-- name    : GlobalTheory.ChainPts.SysB.OmegaRes.dualMod_square
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T00:44:59.934107+00:00
-- url     : https://prove2.me/theorems/2afdd832-636e-5ea3-b220-e00d7043c5ba
-- title:
--   Omega Res: dual Mod square
-- statement:
--   The Omega Res construction uses the dual Mod square property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDualFamily.lean#L106-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDualFamily.lean#L106-L113

import Mathlib
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
import Definitions.hex_81.hex_49.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SplitMapEqZeroOfMemAnn
import Definitions.hex_ca.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TanEvBaseChange
import Definitions.hex_74.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfIsGrpPullback
import Definitions.hex_a7.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteProjectiveCotangentGlobalSectionsGroupSche
import Definitions.hex_b9.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualFamily
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.GroupBplus
open GlobalTheory.DeRham (spOver)
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.SysB GlobalTheory.ChainPts.SysB.OmegaRes
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {A A' : Type} [CommRing A] [CommRing A']
variable (p n : ℕ) [Algebra A A']
variable (A A')

theorem GlobalTheory.ChainPts.SysB.OmegaRes.dualMod_square : (spOver (dualMod A A' p n)).left ≫ (spOver (epsTo A (ModPow p A n))).left =
    (spOver (epsTo A' (ModPow p A' n))).left ≫ spMap (dualMap (algebraMap A A')) := by sorry
