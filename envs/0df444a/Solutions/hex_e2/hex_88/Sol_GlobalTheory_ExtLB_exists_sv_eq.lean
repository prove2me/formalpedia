-- Prove2me | solution 1 for GlobalTheory.ExtLB.exists_sv_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:21:41.245366+00:00
-- url     : https://prove2.me/submissions/a18d070d-196f-4123-8dba-cd90188d1651

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Definitions.hex_74.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericSectionExtendsNormal
import Theorems.hex_c1.hex_e9.Thm_GlobalTheory_ExtLB_gs_eq_toSt
import Theorems.hex_87.hex_81.Thm_GlobalTheory_ExtLB_toSt_bijective
import Theorems.hex_8d.hex_1d.Thm_GlobalTheory_sec_extend_of_nonzeroLocus
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_08.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_stalkMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.ExtLB
open IsLocalRing
variable {X : Scheme.{0}} {A B : Type} [CommRing A] [CommRing B]
variable {L : LB X}
namespace GlobalTheory.ExtLB
theorem _root_.solution [CompactSpace X] [QuasiSeparatedSpace X] (hL : L.IsLB) [IsLocalRing A] {d : ℕ} (s : H0 L d)
    (x : Sp A ⟶ X) {i : L.ι} (h : ⊤ ≤ x ⁻¹ᵁ L.U i) (hs : ⊤ ≤ x ⁻¹ᵁ nonzeroLocus s) (a : Γ(X, nonzeroLocus s)) :
    ∃ (m : ℕ) (t : H0 L (d * m)), sv t x h = sv s x h ^ m * ev x _ hs a := by
  obtain ⟨m, t, ht⟩ := (sec_extend_of_nonzeroLocus X L hL d s).1 a
  refine ⟨m, t, toSt_bijective.1 ?_⟩
  have e := congrArg (x.stalkMap (cp A)).hom (ht (x (cp A)) (fun _ => i) (hs (Set.mem_univ _)) (h (Set.mem_univ _)))
  rw [map_mul, map_pow] at e
  have k : ∀ (U : X.Opens) (hU : ⊤ ≤ x ⁻¹ᵁ U) (b : Γ(X, U)),
      (x.stalkMap (cp A)).hom (gs (𝟙 X) (x (cp A)) U b) = toSt (cp A) (ev x U hU b) := fun U hU b =>
    (gs_stalkMap x (cp A) U (hU (Set.mem_univ _)) b).symm.trans (gs_eq_toSt x U hU _ b)
  rw [map_mul, map_pow]
  exact (k _ (le_chart h) _).symm.trans (e.trans (congrArg₂ (· * ·) (congrArg (· ^ m) (k _ (le_chart h) _)) (k _ hs _)))
end GlobalTheory.ExtLB
