-- Prove2me | Theorems.hex_04.hex_2f.Thm_GlobalTheory_PolExtend_extAt_of_rel
-- name    : GlobalTheory.PolExtend.extAt_of_rel
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T22:06:12.116799+00:00
-- url     : https://prove2.me/theorems/042f1d27-66c0-58b3-abd0-6a3055c0a816
-- title:
--   Pol Extend: ext At of rel
-- statement:
--   The Pol Extend construction uses the ext At of rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PolAVIsoExtendsOfIsIntegrallyClosed.lean#L118-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PolAVIsoExtendsOfIsIntegrallyClosed.lean#L118-L212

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

theorem GlobalTheory.PolExtend.extAt_of_rel {S U P X : Scheme.{0}} [IsLocallyNoetherian S] [GlobalTheory.IsNormalScheme S] (j : U ⟶ S)
    [IsPreimmersion j] [Flat j] [IsDominant j] [QuasiCompact j] (p : P ⟶ S) [Smooth p] [GeometricallyIntegral p]
    {e : S ⟶ P} (he : e ≫ p = 𝟙 S) {L : LB X} {L' : LB P} (hL : L.IsLB) (hL' : L'.IsLB)
    {g : pullback p j ⟶ X} (v : LB.Iso (L'.pull (pullback.fst p j)) (L.pull g)) (hv : v.IsGen) {e₀ : S ⟶ X}
    {eU : U ⟶ pullback p j} (w : eU ≫ pullback.fst p j = j ≫ e) {j₀ : L.ι} {j₀' : L'.ι}
    (h₀ : ∀ s, e₀ s ∈ L.U j₀) (h₀' : ∀ s, e s ∈ L'.U j₀')
    (hn : ∀ (T : Scheme.{0}) (κ : T ⟶ U) (z : T), gw v (κ ≫ eU) z j₀ (fun _ => j₀') = 1)
    (hG : ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (l : Sp V ⟶ S)
      (κ : Sp (FractionRing V) ⟶ U), κ ≫ j = jK V ≫ l → ∃ G : pullback p l ⟶ X,
        (∀ ψ : pullback (pullback.snd p l) (jK V) ⟶ pullback p j,
          ψ ≫ pullback.fst p j = pullback.fst _ _ ≫ pullback.fst p l → ψ ≫ g = pullback.fst _ _ ≫ G) ∧
        ∀ eV : Sp V ⟶ pullback p l, eV ≫ pullback.fst p l = l ≫ e → eV ≫ pullback.snd p l = 𝟙 _ →
          eV ≫ G = l ≫ e₀)
    {n : ℕ} (b : H0 L n) (a : L'.ι) (τ : Γ(pullback p j, pullback.fst p j ⁻¹ᵁ L'.U a))
    (hτ : ∀ (T : Scheme.{0}) (r : T ⟶ pullback p j) (z : T) (i : L.ι), g (r z) ∈ L.U i →
      pullback.fst p j (r z) ∈ L'.U a →
      vl b (r ≫ g) z (fun _ => i) = (gw v r z i (fun _ => a)).val ^ n * gs r z _ τ)
    (y : P) (hx : Order.coheight (p y) = 1) (ha : y ∈ L'.U a) : ExtAt (pullback.fst p j) (L'.U a) τ y := by sorry
