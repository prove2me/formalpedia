-- Prove2me | solution 1 for GlobalTheory.GenusTwoPureComparison.Cmp.eqv_fst_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:43:29.650234+00:00
-- url     : https://prove2.me/submissions/8fa9a12b-dc4e-479a-874e-710f55b4bb79

import Mathlib
import Definitions.hex_05.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsAlgClosedResidueFieldOfAic
import Definitions.hex_15.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPolynomialSubringMaximalIntegralStatement
import Definitions.hex_64.hex_65.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralClosureMaximalResidueOfAlgClosedStatement
import Definitions.hex_20.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLocalSubringMonicRootsResidueStatement
import Definitions.hex_8d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAicLocalSubring
import Theorems.hex_bf.hex_13.Thm_GlobalTheory_GenusTwoPureComparison_Cmp_eqv_iso
import Theorems.hex_c6.hex_18.Thm_GlobalTheory_GenusTwoPureComparison_Cmp_eqv_trans
import Theorems.hex_e2.hex_70.Thm_GlobalTheory_GenusTwoPureComparison_Cmp_fst_comp_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GenusTwoPureComparison GlobalTheory.GenusTwoPureComparison.Cmp
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
variable {R : Type} [CommRing R] (F : Shv R)
variable {X Y W S : Scheme.{0}} (p : X ⟶ S) (d : Y ⟶ S) (g : W ⟶ Y)
namespace GlobalTheory.GenusTwoPureComparison.Cmp
theorem _root_.solution (h1 : Eqv R (sch.map (pullback.fst (pullback.snd p d) g)) F)
    (h2 : Eqv R (sch.map (pullback.fst p d)) F) : Eqv R (sch.map (pullback.fst p (g ≫ d))) F := by
  rw [fst_comp_eq, Functor.map_comp, Functor.map_comp]
  exact eqv_trans F (eqv_iso F _) (eqv_trans F h1 h2)
end GlobalTheory.GenusTwoPureComparison.Cmp
