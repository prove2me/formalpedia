-- Prove2me | solution 1 for GlobalTheory.T.cotangent_torsion_compat_restriction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T23:39:59.588786+00:00
-- url     : https://prove2.me/submissions/47fac7df-4d0f-40d2-94a8-e291cb44dfcb

import Mathlib
import Definitions.hex_44.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotangentTorsionCompatRestriction
import Mathlib
import Definitions.hex_a4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpOverFstComp
import Definitions.hex_c3.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotangentTorsionCompatRestrictionStatement
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_88.hex_2e.Thm_P2M_GlobalTheory_OpenOmega_cotMap_res_cn__416141d902b9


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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
open GlobalTheory.SqZeroPt
open scoped GlobalTheory.SqZeroPt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.OpenOmega
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (G : Over (Sp R)) [GrpObj G] (GG : PDivGroup p R) (θ : TorsionMap G GG) (n : ℕ) (hs : PtSurj θ n) (hs' : PtSurj θ (n + 1)), SpecProp θ (n + 1) hs' → ∀ w : Wmod G, cotMap (GG.res n) (cnθ θ (n + 1) hs' w) = cnθ θ n hs w := by
  first | exact @GlobalTheory.OpenOmega.cotMap_res_cnθ | exact GlobalTheory.OpenOmega.cotMap_res_cnθ | (intros; apply GlobalTheory.OpenOmega.cotMap_res_cnθ <;> assumption)
end _root_.GlobalTheory.T
