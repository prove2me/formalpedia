-- Prove2me | solution 1 for GlobalTheory.FormTies.shortTh_fg_of_Thc_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:04:37.164136+00:00
-- url     : https://prove2.me/submissions/6996a312-c9f7-4686-9bcf-d0511826fe56

import Mathlib
import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_1b.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecPJThAllNeBot
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
import Definitions.hex_2c.hex_03.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_OEOsInjective
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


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
open GlobalTheory GlobalTheory.FormTies
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
open scoped TensorProduct
variable {D : D7}
variable {B : WeightFamilies.Prov D} {P6 : ModuliIntegralCharts.Prov D} {j : ℕ}
namespace GlobalTheory.FormTies
theorem _root_.solution (X : WeightAlgebra.PJ D B P6 j) (w : WeightFamilies.Wt D j) {s : 𝓞 B.KO} (hs : s ≠ 0)
    (hle : X.Thc s w ≤ B.Mlat j w) (hM : (B.Mlat j w).FG) : (X.shortTh w).FG := by
  set t : 𝓞 B.KO := ((D.host.g 0 * D.host.g 1 : ℕ) : 𝓞 B.KO) ^ (D.R.f * D.R.r * w.n) with ht
  have ht0 : t ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (mul_ne_zero (D.host.g_prime 0).ne_zero (D.host.g_prime 1).ne_zero))
  have hinj : ∀ a : 𝓞 B.KO, a ≠ 0 →
      Function.Injective (a • (LinearMap.id : B.Cusp j w →ₗ[𝓞 B.KO] B.Cusp j w)) := by
    intro a ha x y hxy
    have ha' : (a : B.KO) ≠ 0 := fun h => ha (RingOfIntegers.coe_eq_zero_iff.1 h)
    have e : (a : B.KO) • x = (a : B.KO) • y :=
      (algebraMap_smul B.KO a x).trans ((show a • x = a • y from hxy).trans (algebraMap_smul B.KO a y).symm)
    exact smul_right_injective _ ha' e
  have h1 : (X.Thc s w).FG := hM.of_le hle
  exact Submodule.fg_of_fg_map_injective _ (hinj t ht0) (Submodule.fg_of_fg_map_injective _ (hinj s hs) h1)
end GlobalTheory.FormTies
