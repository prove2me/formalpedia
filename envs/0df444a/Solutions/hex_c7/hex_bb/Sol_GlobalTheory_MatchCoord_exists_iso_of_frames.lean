-- Prove2me | solution 1 for GlobalTheory.MatchCoord.exists_iso_of_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:28:17.025031+00:00
-- url     : https://prove2.me/submissions/08eb9150-a410-4731-8dc5-daa01eb10958

import Mathlib
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_c5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UnifPreGenericFibreSurjectiveAppTopAndIsIntegral
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_d1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MeetsOpensOfSeparatesSections
import Theorems.hex_92.hex_96.Thm_GlobalTheory_MatchCoord_MeetsOpens_exists_lbIso
import Theorems.hex_a9.hex_84.Thm_GlobalTheory_MatchCoord_meetsOpens_of_separatesSections
import Theorems.hex_e2.hex_c4.Thm_GlobalTheory_MatchCoord_hom_ext_of_separatesSections
import Theorems.hex_3c.hex_eb.Thm_GlobalTheory_MatchCoord_exists_over_hom
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_99.hex_a5.Thm_GlobalTheory_AmpleSpan_polarized_abelian_embeds_by_sections
import Theorems.hex_f6.hex_e2.Thm_GlobalTheory_isIntegral_left_of_isAbelianScheme_field
import Theorems.hex_7b.hex_1f.Thm_GlobalTheory_rigidity_holds
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
namespace GlobalTheory.MatchCoord
theorem _root_.solution (hA : AmpleSt) {j₀ : J} (h₀ : x j₀ = 1) (h₀' : x' j₀ = 1)
    (hτ : ∀ j, IsFrameAt (F := F) P.L (x j).left (τ j)) (hτ' : ∀ j, IsFrameAt (F := F) P'.L (x' j).left (τ' j))
    {N M : ℕ} (hN : 4 ≤ N) (hM : M = N + 1) {I K : Type} [Fintype I] [Fintype K]
    (s : I → H0 P.L N) (s' : I → H0 P'.L N) (t : K → H0 P.L M) (t' : K → H0 P'.L M)
    (hs : ∀ u, InSpan P.A.hom s u) (hs' : ∀ u, InSpan P'.A.hom s' u)
    (ht : ∀ u, InSpan P.A.hom t u) (ht' : ∀ u, InSpan P'.A.hom t' u)
    (vs : ∀ i j, ∃ c, HasValueAt (F := F) (s i) (x j).left (τ j) c ∧ HasValueAt (F := F) (s' i) (x' j).left (τ' j) c)
    (vt : ∀ i j, ∃ c, HasValueAt (F := F) (t i) (x j).left (τ j) c ∧ HasValueAt (F := F) (t' i) (x' j).left (τ' j) c)
    (dense : SeparatesSections (F := F) P.L fun j => (x j).left)
    (dense' : SeparatesSections (F := F) P'.L fun j => (x' j).left) :
    ∃ β : P.A ≅ P'.A, IsMonHom β.hom ∧ (∀ j, x j ≫ β.hom = x' j) ∧
      ∃ w : LB.Iso P.L (P'.L.pull β.hom.left), w.IsGen ∧ ∀ j a a', ⊤ ≤ (x j).left ⁻¹ᵁ P.L.U a →
        ⊤ ≤ (x' j).left ⁻¹ᵁ P'.L.U a' → valF (F := F) (x j).left _ (w.s (fun _ => a', a)).val * τ j a = τ' j a' := by
  have := isIntegral_left_of_isAbelianScheme_field P.A P.isAb
  have es := polarized_abelian_embeds_by_sections hA P hN s hs
  have es' := polarized_abelian_embeds_by_sections hA P' hN s' hs'
  obtain ⟨β, hβ⟩ := exists_over_hom hτ hτ' s s' es es' vs dense
  obtain ⟨δ, hδ⟩ := exists_over_hom hτ' hτ s' s es' es (fun i j => (vs i j).imp fun _ h => h.symm) dense'
  refine ⟨⟨β, δ, hom_ext_of_separatesSections P P dense fun j => ?_,
    hom_ext_of_separatesSections P' P' dense' fun j => ?_⟩, rigidity_holds _ _ _ P.isAb P'.isAb β ?_, hβ, ?_⟩
  · rw [← Category.assoc, hβ, hδ, Category.comp_id]
  · rw [← Category.assoc, hδ, hβ, Category.comp_id]
  · have e := hβ j₀
    rw [h₀, h₀', Hom.one_def, Hom.one_def, Category.assoc] at e
    have : IsIso (toUnit (baseOver (Spec (CommRingCat.of F)))) :=
      isIso_of_isTerminal Over.mkIdTerminal isTerminalTensorUnit _
    exact (cancel_epi _).1 e
  · exact (meetsOpens_of_separatesSections P dense).exists_lbIso (x' := fun j => (x' j).left) β.left
      (fun j => congrArg CommaMorphism.left (hβ j)) hτ hτ' hM s s' t t' es.1 es'.1
      (polarized_abelian_embeds_by_sections hA P (by omega) t ht).1 (polarized_abelian_embeds_by_sections hA P' (by omega) t' ht').1 vs vt
end GlobalTheory.MatchCoord
