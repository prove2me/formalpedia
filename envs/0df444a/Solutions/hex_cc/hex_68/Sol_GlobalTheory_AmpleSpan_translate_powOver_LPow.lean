-- Prove2me | solution 1 for GlobalTheory.AmpleSpan.translate_powOver_LPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:40:46.464434+00:00
-- url     : https://prove2.me/submissions/5f19f6e3-39d2-4165-b60b-7db5ea18f233

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Theorems.hex_76.hex_92.Thm_GlobalTheory_AmpleSpan_existsUnique_secScal
import Theorems.hex_ab.hex_31.Thm_GlobalTheory_AmpleSpan_exists_equiv_secScal
import Theorems.hex_1e.hex_d4.Thm_GlobalTheory_AmpleSpan_formEq_const
import Theorems.hex_2e.hex_49.Thm_GlobalTheory_AmpleSpan_exists_isPullback_restrict
import Theorems.hex_8e.hex_ba.Thm_GlobalTheory_AmpleSpan_sum_one_fin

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
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AmpleSpan
open ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.DVR
variable {X X' Y Y' Z : Scheme.{0}}
variable {S : Scheme.{0}} (A : Over S) [GrpObj A] {L : LB A.left} {N : ℕ}
namespace GlobalTheory.AmpleSpan
theorem _root_.solution (hL : L.IsLB) (N : ℕ) {U : S.Opens} (T : Over S)
    (g : T.left ⟶ U.toScheme) (hg : g ≫ U.ι = T.hom) :
    ∃ h : (T ⊗ A).left ⟶ (A.hom ⁻¹ᵁ U).toScheme, h ≫ (A.hom ⁻¹ᵁ U).ι = (snd T A).left ∧
      IsPullback h (fst T A).left (A.hom ∣_ U) g ∧
      (∀ s : LB.Sec (powOver A L U N), ∃! s' : LB.Sec (LPow A L N T),
        GeneratorPullback.SecScal L _ _ s' _ _ s h 1) ∧
      (IsIso g → ∃ E : LB.Sec (powOver A L U N) ≃ LB.Sec (LPow A L N T),
        ∀ s s', GeneratorPullback.SecScal L _ _ s' _ _ s h 1 ↔ E s = s') := by
  obtain ⟨h, e, sq⟩ := exists_isPullback_restrict A (φ := (snd T A).left) (f' := (fst T A).left)
    (g := g) (by rw [hg]; exact (IsPullback.of_hasPullback T.hom A.hom).flip)
  refine ⟨h, e, sq, fun s => existsUnique_secScal hL (formEq_const e (sum_one_fin N)) s, fun _ => ?_⟩
  have : IsIso h := sq.isIso_fst_of_isIso
  exact exists_equiv_secScal hL (formEq_const e (sum_one_fin N))
end GlobalTheory.AmpleSpan
