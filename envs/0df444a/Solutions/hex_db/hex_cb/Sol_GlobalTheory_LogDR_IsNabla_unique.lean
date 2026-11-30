-- Prove2me | solution 1 for GlobalTheory.LogDR.IsNabla.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:10:33.740224+00:00
-- url     : https://prove2.me/submissions/e9ede9b5-6360-4bec-819e-f5892aebd271

import Mathlib
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_25.hex_47.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactification_bcf75bfa1b1cbe2d
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.LogKS
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LogDR
variable {R : Type} [CommRing R]
variable (A : Over (Sp R)) [GrpObj A]
variable {A}
variable {D : Derivation ℤ R R}
namespace GlobalTheory.LogDR
namespace IsNabla
theorem _root_.solution (H : Submodule.span (DualNumber R) (Set.range (derMor A D).pull) = ⊤) {h k k' : HdR A}
    (e : IsNabla D h k) (e' : IsNabla D h k') : k = k' := by
  obtain ⟨d, a, b⟩ := e
  obtain ⟨d', a', b'⟩ := e'
  obtain rfl : d = d' := LinearMap.ext_on_range H fun c ↦ (a c).trans (a' c).symm
  refine LinearMap.ext fun c ↦ ?_
  simpa using congrArg TrivSqZeroExt.snd ((b c).symm.trans (b' c))
end IsNabla
end GlobalTheory.LogDR
