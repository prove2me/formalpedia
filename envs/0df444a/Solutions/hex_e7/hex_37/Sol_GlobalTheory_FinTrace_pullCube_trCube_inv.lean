-- Prove2me | solution 1 for GlobalTheory.FinTrace.pullCube_trCube_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:38:18.632123+00:00
-- url     : https://prove2.me/submissions/17b33c5d-f808-46c0-b2fd-4599bd321c4e

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_77.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSecOfFinite
import Definitions.hex_6f.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineFiniteProjectiveRankAtStalk
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinFreeAwayOfFinitePresentation
import Theorems.hex_ac.hex_07.Thm_GlobalTheory_FinTrace_finrank_app_of_finrank
import Theorems.hex_c8.hex_b3.Thm_GlobalTheory_FinTrace_trSec_pull
import Theorems.hex_90.hex_d2.Thm_GlobalTheory_AbLaw_SecOn_pullLE_self
import Theorems.hex_69.hex_69.Thm_GlobalTheory_AbLaw_SecOn_restrict_pullLE
import Theorems.hex_64.hex_dd.Thm_GlobalTheory_FlatNorm_Generates_restrict
import Theorems.hex_79.hex_05.Thm_GlobalTheory_MulLawsCompare_DualRefines_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.FinTrace
open GlobalTheory.FiniteAmple GlobalTheory.LB GlobalTheory.AbLaw
variable {X Y : Scheme.{0}} (f : X ⟶ Y) {R : Type} [CommRing R] (q : Y ⟶ Spec (CommRingCat.of R))
  [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]
namespace GlobalTheory.FinTrace
theorem _root_.solution (r : ℕ) (hr : ∀ y, f.finrank y = r) (hu : IsUnit (r : Γ(Y, ⊤)))
    (L : LB Y) {κ : Type} (D : κ → Y.Opens) :
    pullCube f q L D ≫ trCube f q L D ≫ funCube q (hu.unit⁻¹).val L D = 𝟙 _ := by
  ext s x
  obtain ⟨y, rfl⟩ : ∃ y : SecOn L (⨅ i ∈ s, D i), y = x := ⟨x, rfl⟩
  change rs Y (le_top : (⨅ i ∈ s, D i) ≤ ⊤) (hu.unit⁻¹).val •
    trSec f _ (SecOn.restrict (L.pull f) (preimage_biInf D f s).le
      (SecOn.pullLE L f _ _ (preimage_biInf D f s).ge y)) = y
  rw [SecOn.restrict_pullLE]
  erw [SecOn.pullLE_self, trSec_pull f r (finrank_app_of_finrank f r hr)]
  rw [smul_smul, ← map_natCast (rs Y (le_top : (⨅ i ∈ s, D i) ≤ ⊤)) r, ← map_mul, IsUnit.val_inv_mul,
    map_one, one_smul]
end GlobalTheory.FinTrace
