-- Prove2me | Theorems.hex_3c.hex_f1.Thm_GlobalTheory_CompanionTheory_Ar_SecTheta_val_ratio
-- name    : GlobalTheory.CompanionTheory.Ar.SecTheta.val_ratio
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:12:21.319128+00:00
-- url     : https://prove2.me/theorems/3cf18de6-18ee-4a9e-9dd8-3358488c0ef3
-- title:
--   Sec Theta: val ratio
-- statement:
--   The Sec Theta construction uses the val ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsThetaBasisOfFactor.lean#L228-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsThetaBasisOfFactor.lean#L228-L250

import Mathlib
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_e6.hex_71.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_SectionsPowThetaFunctions
import Definitions.hex_5a.hex_70.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsThetaBasisOfFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SecTheta
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ}
variable (u : HolUnif A L g)
variable {u}

theorem GlobalTheory.CompanionTheory.Ar.SecTheta.val_ratio (hL : L.IsLB) {N : ℕ} {si sj : LB.Sec (Out.powOver A L ⊤ N)}
    {Θi Θj : (Fin g → ℂ) → ℂ}
    (hi : ∀ z j, ⊤ ≤ (lp (u.ex z)) ⁻¹ᵁ (Out.powOver A L ⊤ N).U j →
      Θi z = valAt' (lp (u.ex z)) ((Out.powOver A L ⊤ N).U j) (si.f j) / ∏ k, u.fr (j k) z)
    (hj : ∀ z j, ⊤ ≤ (lp (u.ex z)) ⁻¹ᵁ (Out.powOver A L ⊤ N).U j →
      Θj z = valAt' (lp (u.ex z)) ((Out.powOver A L ⊤ N).U j) (sj.f j) / ∏ k, u.fr (j k) z)
    (r : Γ((A.hom ⁻¹ᵁ ⊤).toScheme, Out.nonzeroLocus si))
    (hr : ∀ k, ((A.hom ⁻¹ᵁ ⊤).toScheme.presheaf.map (homOfLE (inf_le_right :
              Out.nonzeroLocus si ⊓ (Out.powOver A L ⊤ N).U k ≤ (Out.powOver A L ⊤ N).U k)).op).hom
                (sj.f k) =
            ((A.hom ⁻¹ᵁ ⊤).toScheme.presheaf.map (homOfLE (inf_le_left :
              Out.nonzeroLocus si ⊓ (Out.powOver A L ⊤ N).U k ≤ Out.nonzeroLocus si)).op).hom r *
            ((A.hom ⁻¹ᵁ ⊤).toScheme.presheaf.map (homOfLE (inf_le_right :
              Out.nonzeroLocus si ⊓ (Out.powOver A L ⊤ N).U k ≤ (Out.powOver A L ⊤ N).U k)).op).hom
                (si.f k))
    (z : Fin g → ℂ) (hz : ⊤ ≤ (lp (u.ex z)) ⁻¹ᵁ Out.nonzeroLocus si) :
    valAt' (lp (u.ex z)) (Out.nonzeroLocus si) r * Θi z = Θj z := by sorry
