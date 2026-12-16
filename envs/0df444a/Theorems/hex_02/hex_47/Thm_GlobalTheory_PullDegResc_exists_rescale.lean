-- Prove2me | Theorems.hex_02.hex_47.Thm_GlobalTheory_PullDegResc_exists_rescale
-- name    : GlobalTheory.PullDegResc.exists_rescale
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:03:22.292716+00:00
-- url     : https://prove2.me/theorems/0247f85f-ba00-5c69-97b4-388d70f0a842
-- title:
--   Pull Deg Resc: exists rescale
-- statement:
--   The Pull Deg Resc construction uses the exists rescale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPsiOnRescale.lean#L67-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPsiOnRescale.lean#L67-L125

import Mathlib
import Definitions.hex_ce.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EvenDefect
import Definitions.hex_c9.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPullDegCompData
import Definitions.hex_52.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitOfBasicOpenTop
import Definitions.hex_c6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsScalarFormTraceForm
import Definitions.hex_26.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPsiOnRescale
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f0.hex_93.Thm_GlobalTheory_ClosureGroup_exists_rescale
import Theorems.hex_fa.hex_c2.Thm_GlobalTheory_CoordSep_exists_rescale
import Theorems.hex_15.hex_e6.Thm_GlobalTheory_KeyPow_exists_rescale
import Theorems.hex_74.hex_97.Thm_GlobalTheory_ThetaFamily_IsFibreFrame_rescale
import Theorems.hex_6e.hex_14.Thm_GlobalTheory_ThetaSplit_exists_rescale

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.PullDegResc
open GlobalTheory.ArcPull GlobalTheory.ArcQ GlobalTheory.RescaleLift
open GlobalTheory.PsiEvenPull (proj)

theorem GlobalTheory.PullDegResc.exists_rescale {R₀ R : Type} [CommRing R₀] [IsDomain R₀] [CommRing R] [IsDomain R] {φ : R₀ →+* R}
    {D₁ : DegPre R₀} {D : DegPre R} (h : IsPullDeg φ D₁ D) (κ₀ : D₁.X → (FractionRing R₀)ˣ)
    (κ : D.X → (FractionRing R)ˣ) {I : Type} [Fintype I] (s : I → R₀) (hs : ∀ k, φ (s k) ≠ 0) (n : D₁.X → I → ℤ)
    (h₀ : ∀ y, (κ₀ y : FractionRing R₀) = ∏ k, algebraMap R₀ (FractionRing R₀) (s k) ^ n y k)
    (h₁ : ∀ x, (κ x : FractionRing R) = ∏ k, algebraMap R (FractionRing R) (φ (s k)) ^ n (h.xe x) k) :
    ∃ h' : IsPullDeg φ (GlobalTheory.PolDeg.rescale D₁ κ₀) (GlobalTheory.PolDeg.rescale D κ), proj h' = proj h ∧ ∀ x, h'.xe x = h.xe x := by sorry
