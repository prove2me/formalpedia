-- Prove2me | Theorems.hex_21.hex_6e.Thm_GlobalTheory_PolExtend_exists_iso_of_rel
-- name    : GlobalTheory.PolExtend.exists_iso_of_rel
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T21:42:56.494295+00:00
-- url     : https://prove2.me/theorems/216e40cb-015d-4e93-971b-3086908a2c50
-- title:
--   Pol Extend: exists iso of rel
-- statement:
--   The Pol Extend construction uses the exists iso of rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PolAVIsoExtendsOfIsIntegrallyClosed.lean#L275-L359
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PolAVIsoExtendsOfIsIntegrallyClosed.lean#L275-L359

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_aa.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquiv
import Definitions.hex_2c.hex_47.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfCompatibleAbelianThickenings
import Definitions.hex_d6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOpenNonzeroLocusOfUniversallyClosed
import Definitions.hex_19.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLineBundleGeneratorExtendingDensePart
import Definitions.hex_dd.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FiniteResidueFieldIntegralClosurePadicInt
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_c9.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolAVIsoExtendsOfIsIntegrallyClosed
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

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
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.PolExtend
open GlobalTheory.Algebraise GlobalTheory.SectionRingIso GlobalTheory.GenericExtend TopologicalSpace

theorem GlobalTheory.PolExtend.exists_iso_of_rel (hA : AmpleSt) {R : Type} [CommRing R] [IsNoetherianRing R]
    (P P' : PolAV (Spec (CommRingCat.of R))) {T : Scheme.{0}} (g : T ⟶ P.A.left) (g' : T ⟶ P'.A.left)
    (v : LB.Iso (P'.L.pull g') (P.L.pull g)) (hv : v.IsGen) (hbase : g ≫ P.A.hom = g' ≫ P'.A.hom)
    (E₁ : ∀ (n : ℕ) (b : H0 P.L n), ∃! a : H0 P'.L n,
      Rel (T := fun _ => T) (fun _ => g) (fun _ => g') (fun _ => v) a b)
    (E₂ : ∀ (n : ℕ) (a : H0 P'.L n), ∃! b : H0 P.L n,
      Rel (T := fun _ => T) (fun _ => g) (fun _ => g') (fun _ => v) a b) :
    ∃ Ψ : P'.A ≅ P.A, g = g' ≫ Ψ.hom.left ∧ LBIso P'.L (P.L.pull Ψ.hom.left) := by sorry
