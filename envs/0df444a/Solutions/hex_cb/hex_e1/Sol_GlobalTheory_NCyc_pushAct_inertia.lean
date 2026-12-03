-- Prove2me | solution 1 for GlobalTheory.NCyc.pushAct_inertia
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T23:44:42.25514+00:00
-- url     : https://prove2.me/submissions/e2e978aa-14bf-4b46-9d5c-1e2eb933be2a

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ProjectiveSpaceOverSpec
import Definitions.hex_4c.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsSepClosedResidueFieldPowerSeriesComplex
import Theorems.hex_b2.hex_31.Thm_GlobalTheory_NCyc_pushAut_inertia

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open GlobalTheory GlobalTheory.NCyc
variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
variable {O : Type} [CommRing O] [HenselianLocalRing O] [IsSepClosed (ResidueField O)] (K : Type) [Field K] [Algebra O K]
variable [IsAlgClosed K] [FaithfulSMul O K] [Algebra.IsAlgebraic O K]
variable {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of O))
variable {p} {Y : Scheme.{0}} {q : Y ⟶ Spec (CommRingCat.of O)}
variable (p)
namespace GlobalTheory.NCyc
theorem _root_.solution {X' : Scheme.{0}} (π : X' ⟶ X) {G : Type} [Group G] (ρ : G →* End X')
    (hρ : ∀ g, ρ g ≫ π = π) (n : ℕ) (x : SpecialPoint p) (L : StrictLoc X x.1) (g : G) (σ : K ≃ₐ[O] K) :
    (pushAct R K p π ρ hρ n x L g).comp (pushInertia R K p π n x L σ) =
      (pushInertia R K p π n x L σ).comp (pushAct R K p π ρ hρ n x L g) :=
  pushAut_inertia R K p π _ (hρ _) n x L σ
end GlobalTheory.NCyc
