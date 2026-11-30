-- Prove2me | solution 1 for GlobalTheory.EmbSpan.span_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:14:07.970997+00:00
-- url     : https://prove2.me/submissions/c4973547-4909-4c72-ace6-cc58a8ae1ea2

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocGenOfTrivial
import Definitions.hex_a3.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ThetaGrpActsLinearly
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecMInvariantEqBotOrUnivAtGeometricPoint
import Definitions.hex_65.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SpanEqTopOfFunctionals
import Definitions.hex_10.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EmbeddingSectionsSpanGeometricFibre
import Theorems.hex_a5.hex_a9.Thm_GlobalTheory_EmbSpan_pt_pow_and_surjective
import Theorems.hex_87.hex_d1.Thm_GlobalTheory_VVRank_span_translates_eq_top
import Theorems.hex_23.hex_a6.Thm_GlobalTheory_secM_invariant_eq_bot_or_univ_at_geometric_point
import Theorems.hex_04.hex_af.Thm_GlobalTheory_thetaGrp_acts_linearly
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.EmbSpan
open ReciprocityTheory.ChartRestriction.G.Out
namespace GlobalTheory.EmbSpan
theorem _root_.solution (hL : Laws) {S : Scheme.{0}} (P : PolAV S) {K : Type} [Field K] [IsAlgClosed K]
    (x : Sp K ⟶ S) {k : ℤ} {n : ℕ} (hk : k = n) (h4 : 4 ≤ n) (hn : (n : K) ≠ 0) {I : Type} [Nonempty I]
    (U : I → ThetaGrp P.A P.L k (Over.mk x)) (hU : ∀ y : Over.mk x ⟶ P.A, y ^ n = 1 → ∃ c, (U c).pt = y)
    (s₁ : LB.Sec (LPow P.A P.L k (Over.mk x))) (σ : I → LB.Sec (LPow P.A P.L k (Over.mk x)))
    (hσ : ∀ c, IsActOf P.A P.L k (U c) s₁ (σ c)) (h0 : (SecM.ofSec P.A s₁ : SecM P.A P.L k (Over.mk x)) ≠ 0) :
    Submodule.span Γ((Over.mk x).left, ⊤)
      (Set.range fun c => (SecM.ofSec P.A (σ c) : SecM P.A P.L k (Over.mk x))) = ⊤ := by
  subst hk
  obtain ⟨ρ, k₁, -, k₃, k₄⟩ := thetaGrp_acts_linearly hL.globalFns S P n (Over.mk x)
  have e : (fun c => (SecM.ofSec P.A (σ c) : SecM P.A P.L n (Over.mk x))) =
      fun c => ρ (U c) (SecM.ofSec P.A s₁) := funext fun c => ((k₁ _ _ _).1 (hσ c)).symm
  rw [e]
  exact VVRank.span_translates_eq_top P.A
    ((secM_invariant_eq_bot_or_univ_at_geometric_point hL.polBaseChange).2 hL.irred S P K x n (Or.inr h4) hn) ρ k₁ k₃ k₄ U
    (fun θ => hU _ ((pt_pow_and_surjective hL P x n (by omega)).1 θ)) _ h0
end GlobalTheory.EmbSpan
