-- Prove2me | Theorems.hex_27.hex_d3.Thm_GlobalTheory_SectionRingIso_exists_loc
-- name    : GlobalTheory.SectionRingIso.exists_loc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:10:45.016858+00:00
-- url     : https://prove2.me/theorems/27d3502a-bf36-411d-93ff-d2952739fb3e
-- title:
--   Section Ring Iso: exists loc
-- statement:
--   The Section Ring Iso construction uses the exists loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsIsoOfSectionRing.lean#L149-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsIsoOfSectionRing.lean#L149-L176

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_1c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.SectionRingIso
open ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
variable {X X' Y Z : Scheme.{0}}

theorem GlobalTheory.SectionRingIso.exists_loc {L : LB X} {L' : LB X'} (Φ : X' ⟶ X) {n m : ℕ} (t : H0 L m) (s : H0 L' n) (j : Fin 1 → L.ι)
    (k : Fin 1 → L'.ι) (W : X'.Opens) (h₁ : W ≤ Φ ⁻¹ᵁ ch L j) (h₂ : W ≤ ch L' k)
    (hu : ∀ x ∈ W, IsUnit (vl t (𝟙 X' ≫ Φ) x j * vl s (𝟙 X') x k)) :
    ∃ f : Γ(X', W)ˣ, ∀ (Z : Scheme.{0}) (r : Z ⟶ X') (z : Z), r z ∈ W →
      (gm r z W f).val = vl t (r ≫ Φ) z j * vl s r z k := by sorry
