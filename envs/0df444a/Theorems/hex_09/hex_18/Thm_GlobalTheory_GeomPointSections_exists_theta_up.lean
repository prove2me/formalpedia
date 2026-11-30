-- Prove2me | Theorems.hex_09.hex_18.Thm_GlobalTheory_GeomPointSections_exists_theta_up
-- name    : GlobalTheory.GeomPointSections.exists_theta_up
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:19:56.288886+00:00
-- url     : https://prove2.me/theorems/09187136-2842-5228-99c6-52273a4c3281
-- title:
--   Geom Point Sections: exists theta up
-- statement:
--   The Geom Point Sections construction uses the exists theta up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/SecMInvariantEqBotOrUnivAtGeometricPoint.lean#L245-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/SecMInvariantEqBotOrUnivAtGeometricPoint.lean#L245-L295

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecMInvariantEqBotOrUnivAtGeometricPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.GeomPointSections
variable {S S' : Scheme.{0}} {A : Over S} {A' : Over S'} [GrpObj A] [GrpObj A'] {L : LB A.left} {L' : LB A'.left}
  {g : A'.left ⟶ A.left} {w : LB.Iso L' (L.pull g)} {T : Over S} {T' : Over S'}
  {h : (T' ⊗ A').left ⟶ (T ⊗ A).left} {k : (T ⊗ A).left ⟶ (T' ⊗ A').left}

theorem GlobalTheory.GeomPointSections.exists_theta_up (hw : PGen w) (hL : L.IsLB) (hL' : L'.IsLB) (hk : k ≫ h = 𝟙 _)
    (hs : (snd T' A').left ≫ g = h ≫ (snd T A).left) {n : ℤ} (θ' : ThetaGrp A' L' n T') (x : T ⟶ A)
    (hx : (translPt A' θ'.pt).left ≫ g = h ≫ (translPt A x).left)
    (hx' : (translT A' θ'.pt).left ≫ h = h ≫ (translT A x).left) :
    ∃ θ : ThetaGrp A L n T, ∀ (s₁ s₂ : LB.Sec (LPow A L n T)) (s₁' s₂' : LB.Sec (LPow A' L' n T')),
      PullRel w (fun _ : Fin 1 => (snd T' A').left) (fun _ => (snd T A).left) (fun _ => n) h s₁.f s₁'.f →
      PullRel w (fun _ : Fin 1 => (snd T' A').left) (fun _ => (snd T A).left) (fun _ => n) h s₂.f s₂'.f →
      IsActOf A' L' n θ' s₁' s₂' → IsActOf A L n θ s₁ s₂ := by sorry
