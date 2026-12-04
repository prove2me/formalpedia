-- Prove2me | solution 1 for GlobalTheory.KS.Leray.isProper_pow_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:08:52.891557+00:00
-- url     : https://prove2.me/submissions/391be5fe-9ea8-49d6-b456-e1c29a9c4fb4

import Mathlib
import Definitions.hex_c7.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HxiTZeroComb
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_2f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatBCKsProj
import Definitions.hex_00.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProperEighthFibrePowerOver
import Definitions.hex_8a.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartBundleQuotientEquivalence
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_2d.hex_9b.Thm_GlobalTheory_FibrePowerProper_isProper_fan_pt
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.EtC GlobalTheory.UPel.HT GlobalTheory.PELU GlobalTheory.KS
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.KS GlobalTheory.KS.Leray
namespace GlobalTheory.KS.Leray
theorem _root_.solution {S : Scheme.{0}} (A : Over S) (hA : IsProper A.hom) (m : ℕ) :
    IsProper (GlobalTheory.KS.pow A m).hom :=
  GlobalTheory.FibrePowerProper.isProper_fan_pt m (fun _ => A) (fun _ => hA) (limit.cone _) (limit.isLimit _)
end GlobalTheory.KS.Leray
