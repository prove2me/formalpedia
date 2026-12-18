-- Prove2me | Theorems.hex_19.hex_e0.Thm_GlobalTheory_ChartForm_bOf_balance
-- name    : GlobalTheory.ChartForm.bOf_balance
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T06:02:03.724321+00:00
-- url     : https://prove2.me/theorems/19e06ece-f427-57cc-a481-7479262048d0
-- title:
--   Chart Form: b Of balance
-- statement:
--   The Chart Form construction uses the b Of balance property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLevelFormAlongDvr.lean#L24-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLevelFormAlongDvr.lean#L24-L44

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_fe.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSymmetricFormAlongDvr
import Definitions.hex_32.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsRingActionOfIsPullDeg
import Definitions.hex_ef.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsRosatiGen
import Definitions.hex_d7.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelFormAlongDvr
import Theorems.hex_ba.hex_06.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_bOf_balance

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ChartForm
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {ϖ : V} (hϖ : Irreducible ϖ) (D : DegPre V)
include hϖ

theorem GlobalTheory.ChartForm.bOf_balance {Q : D.X → ℤ} {O : Type} [Ring O] [StarRing O] [Module O D.X] (ιD : D.OAct O)
    (hQ : QForm.IsQ D ϖ Q) (a : O) (χ χ' : D.X) :
    QForm.bOf D Q (a • χ) χ' = QForm.bOf D Q χ (star a • χ') := by sorry
