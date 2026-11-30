-- Prove2me | solution 1 for GlobalTheory.SqZeroMove.lTensor_leibniz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:20:18.356135+00:00
-- url     : https://prove2.me/submissions/fdddc805-ba8f-4fdb-b7ed-e875e3f7b3d0

import Definitions.hex_3a.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTaylorExpansionOrderOne
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_55.hex_91.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPeriodHom
import Definitions.hex_e3.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LTensorLeibniz
import Definitions.hex_1f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSquareZeroMoveTensorHolomorphic
import Theorems.hex_dd.hex_59.Thm_GlobalTheory_TensorLeibnizRule_lTensor_leibniz


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj Filter Topology TopologicalSpace TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.AnPer GlobalTheory.PeriodFamily
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SqZeroMove
namespace GlobalTheory.SqZeroMove
theorem _root_.solution {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (d : Derivation ℂ S S) (x y : R ⊗[ℂ] S) :
    LinearMap.lTensor R d.toLinearMap (x * y) =
      x * LinearMap.lTensor R d.toLinearMap y + y * LinearMap.lTensor R d.toLinearMap x := by
  first
  | exact @_root_.GlobalTheory.TensorLeibnizRule.lTensor_leibniz
  | exact _root_.GlobalTheory.TensorLeibnizRule.lTensor_leibniz
  | (apply _root_.GlobalTheory.TensorLeibnizRule.lTensor_leibniz <;> assumption)
  | (intros; apply _root_.GlobalTheory.TensorLeibnizRule.lTensor_leibniz <;> assumption)
  | (intros; apply @_root_.GlobalTheory.TensorLeibnizRule.lTensor_leibniz <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.TensorLeibnizRule.lTensor_leibniz ..)
end GlobalTheory.SqZeroMove
