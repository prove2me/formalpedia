-- Prove2me | Theorems.hex_17.hex_3f.Thm_GlobalTheory_FormalGeneric_hom_ext_of_germs
-- name    : GlobalTheory.FormalGeneric.hom_ext_of_germs
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:44:23.732805+00:00
-- url     : https://prove2.me/theorems/173feebd-8b45-5d33-bfb2-7938f9a357de
-- title:
--   Formal Generic: hom ext of germs
-- statement:
--   The Formal Generic construction uses the hom ext of germs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/GenericIsoAgreesOnCompletePoints.lean#L92-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/GenericIsoAgreesOnCompletePoints.lean#L92-L121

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
import Theorems.hex_a8.hex_3d.Thm_GlobalTheory_SectionRingIso_mem_ch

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

theorem GlobalTheory.FormalGeneric.hom_ext_of_germs {X Z : Scheme.{0}} [CompactSpace X] [QuasiSeparatedSpace X] {L : LB X} (hL : L.IsLB)
    {N : ℕ} (hN : 1 ≤ N) {κ : Type} (s : κ → H0 L N) (hcov : ⨆ i, nonzeroLocus (s i) = ⊤)
    (haff : ∀ i, IsAffineOpen (nonzeroLocus (s i))) (f g : Z ⟶ X)
    (H : ∀ (z : Z) (j j' : L.ι), g z ∈ L.U j → f z ∈ L.U j' → ∃ u : (Z.presheaf.stalk z)ˣ, ∀ n : ℕ, 1 ≤ n →
      ∀ a : H0 L n, gs g z _ (a.f (fun _ => j)) = (u ^ n).val * gs f z _ (a.f (fun _ => j'))) : f = g := by sorry
