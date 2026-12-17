-- Prove2me | Theorems.hex_44.hex_95.Thm_GlobalTheory_T_raynaud_coordinate_in_charts_has_character_weight
-- name    : GlobalTheory.T.raynaud_coordinate_in_charts_has_character_weight
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:10:08.978064+00:00
-- url     : https://prove2.me/theorems/4495631f-9cbc-543a-8de6-3e498ed25d81
-- title:
--   T: raynaud coordinate in charts has character weight
-- statement:
--   The T construction uses the raynaud coordinate in charts has character weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RaynaudCoordinateInChartsHasCharacterWeightStatement.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RaynaudCoordinateInChartsHasCharacterWeightStatement.lean#L16-L17

import Mathlib
import Definitions.hex_5a.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RaynaudCoordinateInChartsHasCharacterWeight
import Definitions.hex_10.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkDerField
import Definitions.hex_6a.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RaynaudCoordinateInChartsHasCharacterWeightStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HeatConn
open GlobalTheory.HeatConn
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.raynaud_coordinate_in_charts_has_character_weight : ∀ {R : Type} [CommRing R] [IsDomain R] {Q : DegPre R} {O : Type} [CommRing O] [StarRing O] [Module O Q.X] {oa : Q.OAct O} (Y : Ray oa) (α : Q.X) (t : Fin 4 → Q.P.L.ι) (W : Y.H.left.Opens), W ≤ xU Y α t → IsWt Y α W (rsT (xc Y α t).val W) := by sorry
