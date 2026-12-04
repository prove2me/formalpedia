-- Prove2me | Theorems.hex_0b.hex_6b.Thm_GlobalTheory_FormalGeneric_IsRatio_vl_eq
-- name    : GlobalTheory.FormalGeneric.IsRatio.vl_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:07:52.188158+00:00
-- url     : https://prove2.me/theorems/0b6bff09-f262-502c-aed0-441be84bec84
-- title:
--   Is Ratio: vl eq
-- statement:
--   The Is Ratio construction uses the vl eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/GenericIsoAgreesOnCompletePoints.lean#L253-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/GenericIsoAgreesOnCompletePoints.lean#L253-L295

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_ad.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HomExtOfSecPullEq
import Definitions.hex_2c.hex_47.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfCompatibleAbelianThickenings
import Definitions.hex_67.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IntegralSectionsCorrespond
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_87.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSecKIsUnit
import Definitions.hex_e3.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GenericIsoAgreesOnCompletePoints
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_a8.hex_3d.Thm_GlobalTheory_SectionRingIso_mem_ch
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FormalGeneric
open SectionRingIso (vl ch mem_ch)
open FormalPoint
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D D' : DegData R I}
  {A A' : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G G' : Over (Spec (CommRingCat.of R))}
  [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G'] (U : UnifPre I D A G) (U' : UnifPre I D' A' G')
variable {Φ : D'.toPre.P.A.left ⟶ D.toPre.P.A.left} (w : LB.Iso D'.toPre.P.L (D.toPre.P.L.pull Φ))
  (h : ∀ e, (thickObj R I e G').left ⟶ (thickObj R I e G).left)
  {B : Type} [CommRing B] [Algebra R B] (g' : Spec (CommRingCat.of B) ⟶ G'.left)
  (g : Spec (CommRingCat.of B) ⟶ G.left) (jL : U.LG.L.ι) (jL' : U'.LG.L.ι)

theorem GlobalTheory.FormalGeneric.IsRatio.vl_eq [IsHausdorff (I.map (algebraMap R B)) B] {v : Γ(Spec (CommRingCat.of B), ⊤)ˣ}
    (hv : IsRatio U U' w h g' jL jL' v)
    (hg' : g' ≫ G'.hom = Spec.map (CommRingCat.ofHom (algebraMap R B))) (c' : ⊤ ≤ g' ⁻¹ᵁ U'.LG.L.U jL')
    (c : ⊤ ≤ g ⁻¹ᵁ U.LG.L.U jL)
    (hgg : ∀ (e : ℕ) (Z : Scheme.{0}) (ρ : Z ⟶ Spec (CommRingCat.of B)) (r : Z ⟶ (thickObj R I e G').left),
      r ≫ (fstG I e G').left = ρ ≫ g' → r ≫ h e ≫ (fstG I e G).left = ρ ≫ g)
    {k : ℕ} (σ' : H0 U'.LG.L k) (σ : H0 U.LG.L k)
    (hσ : ∀ (e : ℕ) (Z : Scheme.{0}) (r : Z ⟶ (thickObj R I e G').left) (z : Z) (jM : D.toPre.P.L.ι)
      (jM' : D'.toPre.P.L.ι) (jL : U.LG.L.ι) (jL' : U'.LG.L.ι), Φ ((U'.gt e).pG.left (r z)) ∈ D.toPre.P.L.U jM →
      (U'.gt e).pG.left (r z) ∈ D'.toPre.P.L.U jM' → (fstG I e G).left (h e (r z)) ∈ U.LG.L.U jL →
      (fstG I e G').left (r z) ∈ U'.LG.L.U jL' →
      (Geo.Tor.gw (U.w e) (r ≫ h e) z jM (fun _ => jL) ^ k).val *
          vl σ (r ≫ h e ≫ (fstG I e G).left) z (fun _ => jL) =
        ((Geo.Tor.gw w (r ≫ (U'.gt e).pG.left) z jM jM' * Geo.Tor.gw (U'.w e) r z jM' (fun _ => jL')) ^ k).val *
          vl σ' (r ≫ (fstG I e G').left) z (fun _ => jL'))
    (Z : Scheme.{0}) (ρ : Z ⟶ Spec (CommRingCat.of B)) (z : Z) :
    vl σ (ρ ≫ g) z (fun _ => jL) = (gm ρ z ⊤ v ^ k).val * vl σ' (ρ ≫ g') z (fun _ => jL') := by sorry
