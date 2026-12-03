-- Prove2me | Theorems.hex_0f.hex_e5.Thm_GlobalTheory_canonLB_baseChange
-- name    : GlobalTheory.canonLB_baseChange
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T05:12:07.010389+00:00
-- url     : https://prove2.me/theorems/0fe5fc90-a09d-5bf4-8812-9aad100323d5
-- title:
--   Global Theory: canon LB base Change
-- statement:
--   The Global Theory construction uses the canon LB base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAffineOpenPreimageOfIsPullback.lean#L203-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAffineOpenPreimageOfIsPullback.lean#L203-L216

import Mathlib
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_e6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageOfIsPullback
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
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX isPushout_sections)
open GlobalTheory

theorem GlobalTheory.canonLB_baseChange (k k' : Type) [CommRing k] [CommRing k'] (σ : k →+* k')
    (Y Y' : Scheme.{0}) (p : Y ⟶ Sp k) (p' : Y' ⟶ Sp k') (φ : Y' ⟶ Y) (D : ℕ)
    [SmoothOfRelativeDimension D p] [SmoothOfRelativeDimension D p']
    (H : IsPullback φ p' p (spMap σ)) (K : CanonLB p D) (K' : CanonLB p' D) :
    ∃ w : LB.Iso K'.bundle (K.bundle.pull φ), w.IsGen ∧
      ∀ (i : (K.bundle.pull φ).ι) (j : K'.bundle.ι) (V : Y.Opens)
        (hV : V ≤ K.bundle.U (i PUnit.unit)) (W : Y'.Opens) (hW : W ≤ K'.bundle.U j)
        (h : W ≤ φ ⁻¹ᵁ V) (hw : W ≤ (LB.div (K.bundle.pull φ) K'.bundle).U (i, j))
        (f : Fin D → Γ(Y, V)),
        (φ.appLE V W h).hom (K.jacobian (i PUnit.unit) hV f) =
          resG Y' hw (w.s (i, j)).val * K'.jacobian j hW (fun a => (φ.appLE V W h).hom (f a)) := by sorry
