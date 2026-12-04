-- Prove2me | Theorems.hex_2f.hex_a9.Thm_GlobalTheory_polAV_iso_of_matching_values
-- name    : GlobalTheory.polAV_iso_of_matching_values
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T05:45:50.964017+00:00
-- url     : https://prove2.me/theorems/2fa97d05-432f-540f-90a0-62b9397be568
-- title:
--   Global Theory: pol AV iso of matching values
-- statement:
--   The Global Theory construction uses the pol AV iso of matching values property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/MeetsOpensOfSeparatesSections.lean#L484-L515
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/MeetsOpensOfSeparatesSections.lean#L484-L515

import Mathlib
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_c5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UnifPreGenericFibreSurjectiveAppTopAndIsIntegral
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_d1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MeetsOpensOfSeparatesSections
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.MatchCoord
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AmpleSpan GlobalTheory.ThetaScalar
variable {F : Type} [Field F] {X X' Y : Scheme.{0}} {J : Type*}
variable (P P' : PolAV (Spec (CommRingCat.of F)))
variable {P P'} {x : J → (baseOver (Spec (CommRingCat.of F)) ⟶ P.A)}
  {x' : J → (baseOver (Spec (CommRingCat.of F)) ⟶ P'.A)} {τ : J → P.L.ι → F} {τ' : J → P'.L.ι → F}

theorem GlobalTheory.polAV_iso_of_matching_values (hA : AmpleSt) (P P' : PolAV (Spec (CommRingCat.of F)))
    (x : J → (baseOver (Spec (CommRingCat.of F)) ⟶ P.A)) (x' : J → (baseOver (Spec (CommRingCat.of F)) ⟶ P'.A))
    (j₀ : J) (h₀ : x j₀ = 1) (h₀' : x' j₀ = 1)
    (τ : ∀ j, LB.Gen (P.L.pull (Y := Sp F) (x j).left)) (τ' : ∀ j, LB.Gen (P'.L.pull (Y := Sp F) (x' j).left))
    (hτ : ∀ j, (τ j).IsGen) (hτ' : ∀ j, (τ' j).IsGen) {I K : Type} [Fintype I] [Fintype K]
    (s : I → H0 P.L 4) (s' : I → H0 P'.L 4) (t : K → H0 P.L 5) (t' : K → H0 P'.L 5)
    (hs : ∀ u, InSpan P.A.hom s u) (hs' : ∀ u, InSpan P'.A.hom s' u)
    (ht : ∀ u, InSpan P.A.hom t u) (ht' : ∀ u, InSpan P'.A.hom t' u)
    (vs : ∀ i j, ∃ c : F, HasValueAt (s i) (x j).left (genCoord (τ j)) c ∧
      HasValueAt (s' i) (x' j).left (genCoord (τ' j)) c)
    (vt : ∀ i j, ∃ c : F, HasValueAt (t i) (x j).left (genCoord (τ j)) c ∧
      HasValueAt (t' i) (x' j).left (genCoord (τ' j)) c)
    (dense : SeparatesSections (F := F) P.L fun j => (x j).left)
    (dense' : SeparatesSections (F := F) P'.L fun j => (x' j).left) :
    ∃ β : P.A ≅ P'.A, IsMonHom β.hom ∧ (∀ j, x j ≫ β.hom = x' j) ∧
      (∃ w : LB.Iso P.L (P'.L.pull β.hom.left), w.IsGen ∧ ∀ j, GenRel (F := F) w (τ j) (τ' j) 1) ∧
      ∀ (f : P.A ⟶ P.A) (f' : P'.A ⟶ P'.A) (r : J → J), (∀ j, x j ≫ f = x (r j)) → (∀ j, x' j ≫ f' = x' (r j)) →
        f ≫ β.hom = β.hom ≫ f' := by sorry
