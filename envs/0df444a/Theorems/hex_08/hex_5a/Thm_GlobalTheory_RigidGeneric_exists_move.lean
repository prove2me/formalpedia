-- Prove2me | Theorems.hex_08.hex_5a.Thm_GlobalTheory_RigidGeneric_exists_move
-- name    : GlobalTheory.RigidGeneric.exists_move
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T07:50:23.229183+00:00
-- url     : https://prove2.me/theorems/085a279d-6502-5bd5-80af-05cba982451e
-- title:
--   Rigid Generic: exists move
-- statement:
--   The Rigid Generic construction uses the exists move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsGenericFibreIsoOfCompatibleThickenings.lean#L419-L444
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsGenericFibreIsoOfCompatibleThickenings.lean#L419-L444

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_67.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IntegralSectionsCorrespond
import Definitions.hex_8b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PolAVNonzeroLocusCoverAffine
import Definitions.hex_5a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGenericFibreIsoOfCompatibleThickenings
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull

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
open GlobalTheory GlobalTheory.RigidGeneric
open GlobalTheory.SecRingIso ReciprocityTheory.ChartRestriction.G.DVR

theorem GlobalTheory.RigidGeneric.exists_move {X X' Y Y' W' : Scheme.{0}} {L : LB X} {L' : LB X'} {M : LB Y} {M' : LB Y'} (l : L.IsLB)
    (l' : L'.IsLB) (m : M.IsLB) (m' : M'.IsLB) {ψ : Y ⟶ X} {p : W' ⟶ X'} {g : W' ⟶ Y'} {g' : Y' ⟶ W'}
    (e : g ≫ g' = 𝟙 _) {Φ : Y' ⟶ Y} {v : LB.Iso M (L.pull ψ)} (hv : PGen v) {w₀ : LB.Iso M' (M.pull Φ)} (h₀ : PGen w₀)
    {w : LB.Iso (L'.pull p) (M'.pull g)} (hw : PGen w) {v' : LB.Iso M' (L'.pull (g' ≫ p))}
    (hv' : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y') (z : Z) (j : L'.ι) (i : M'.ι), p (g' (r z)) ∈ L'.U j → r z ∈ M'.U i →
      Geo.Tor.gw v' r z j i = (Geo.Tor.gw w (r ≫ g') z i (fun _ => j))⁻¹) (F : W' ⟶ X) (hF : F = g ≫ Φ ≫ ψ) :
    ∃ u : LB.Iso (L'.pull p) (L.pull F), u.IsGen ∧ ∀ (k : ℕ) (σ : H0 L k) (σ' : H0 L' k) (a : H0 M k) (a' : H0 M' k),
      Pulls v σ a → Pulls w₀ a a' → Pulls v' σ' a' → ∀ (Z : Scheme.{0}) (r : Z ⟶ W') (z : Z) (j : L.ι) (j' : L'.ι),
        F (r z) ∈ L.U j → p (r z) ∈ L'.U j' →
        sw (r ≫ F) z σ j = (Geo.Tor.gw u r z j (fun _ => j') ^ k).val * sw (r ≫ p) z σ' j' := by sorry
