-- Prove2me | solution 1 for GlobalTheory.AmpModel.indep_secOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:00:52.801569+00:00
-- url     : https://prove2.me/submissions/aeee94a9-6bd3-40b3-af54-2735513be55b

import Mathlib
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_0c.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LinearIndependentOfDetMemNonZeroDivisors
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_7e.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CardZerosOnTorsionLeOfSymmetricVeryAmple
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_b2.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOfValFGeneric
import Theorems.hex_d6.hex_b3.Thm_GlobalTheory_AmpModel_valF_pullOn
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.AmpModel
variable {Z : Scheme.{0}} (G : Over Z) {L : LB G.left} (N : ℕ)
namespace GlobalTheory.AmpModel
theorem _root_.solution {W : Z.Opens} {n : ℕ} {τ : Fin n → ∀ j, Γ(G.left, G.hom ⁻¹ᵁ W ⊓ (powAlong L N (𝟙 _)).U j)}
    (hτ : ∀ i, τ i ∈ secOn (powAlong L N (𝟙 _)) (G.hom ⁻¹ᵁ W)) {K : Type} [Field K] (x : Sp K ⟶ W.toScheme) (c : Fin n → K)
    (H : ∀ (g : Sp K ⟶ (Over.mk W.ι ⊗ G).left) j, g ≫ (fst (Over.mk W.ι) G).left = x →
      ∑ i, c i * valF g _ ((secOver G N (hτ i) (Over.mk W.ι) (fun t => t.2)).f j) = 0)
    (g : Sp K ⟶ G.left) (j) (hg : g ≫ G.hom = x ≫ W.ι) : ∑ i, c i * valF g _ (τ i j) = 0 := by
  let g' : Sp K ⟶ (Over.mk W.ι ⊗ G).left := pullback.lift x g hg.symm
  have e : g' ≫ (snd (Over.mk W.ι) G).left = g := pullback.lift_snd _ _ _
  refine Eq.trans (Finset.sum_congr rfl fun i _ => congrArg (c i * ·) ?_) (H g' j (pullback.lift_fst _ _ _))
  exact ((valF_pullOn (hτ i) _ _ g' j).trans (by rw [e])).symm
end GlobalTheory.AmpModel
