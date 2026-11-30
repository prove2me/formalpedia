-- Prove2me | Theorems.hex_42.hex_51.Thm_GlobalTheory_TuplePoint_exists_hom_of_coords
-- name    : GlobalTheory.TuplePoint.exists_hom_of_coords
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:08:57.636933+00:00
-- url     : https://prove2.me/theorems/4251e1a4-36ac-5ca5-a125-27725c36e9a0
-- title:
--   Tuple Point: exists hom of coords
-- statement:
--   The Tuple Point construction uses the exists hom of coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/ValRPullbackTwistingSheafTransition.lean#L222-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/ValRPullbackTwistingSheafTransition.lean#L222-L313

import Mathlib
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_e4.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_AwayLiftCompFromZeroRingHom
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ValRPullbackTwistingSheafTransition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG valR lbPow LBIso)
open ReciprocityTheory.ChartRestriction.G.Semi (LB res pullU)
open GlobalTheory.QCoh.Qcqs GlobalTheory.ProjSpace GlobalTheory.Points
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.TuplePoint
variable {L : Type} [Field L] {X Y : Scheme.{0}}
variable {o : Type} [CommRing o] [Algebra o L]
variable {r M : ℕ}
variable {t : Fin (r + 1) → L} {ht : t ≠ 0}

theorem GlobalTheory.TuplePoint.exists_hom_of_coords [IsReduced X] (η : Sp L ⟶ X) [IsDominant η] (f : X ⟶ Sp o)
    (hf : η ≫ f = spMap (algebraMap o L)) {ι : Type} (U : ι → X.Opens) (hU : ⨆ a, U a = ⊤)
    (hη : ∀ a, ⊤ ≤ η ⁻¹ᵁ U a) {z : Fin (M + 1) → L} (hz : z ≠ 0) (c : ι → Fin (M + 1))
    (hc : ∀ a, z (c a) ≠ 0) (u : ∀ a, Fin (M + 1) → Γ(X, U a))
    (hu : ∀ a k, valR η (U a) (u a k) = z k / z (c a)) :
    ∃ φ : X ⟶ PSpace o M, η ≫ φ = point o z hz ∧ φ ≫ PSpace.str o M = f ∧
      ∀ a, U a ≤ φ ⁻¹ᵁ chart o M (c a) := by sorry
