-- Prove2me | Theorems.hex_09.hex_d3.Thm_GlobalTheory_BasicOpenLocalExtension_appLE_ratio_mul
-- name    : GlobalTheory.BasicOpenLocalExtension.appLE_ratio_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T05:33:04.369072+00:00
-- url     : https://prove2.me/theorems/09d34afd-a1e1-54b5-9b90-1cb50f51dd41
-- title:
--   Basic Open Local Extension: app LE ratio mul
-- statement:
--   The Basic Open Local Extension construction uses the app LE ratio mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemBasicOpenOfMemClosure.lean#L246-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemBasicOpenOfMemClosure.lean#L246-L269

import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_b0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemBasicOpenOfMemClosure
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open GlobalTheory GlobalTheory.BasicOpenLocalExtension
open HomogeneousLocalization
variable {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]

theorem GlobalTheory.BasicOpenLocalExtension.appLE_ratio_mul {T : Scheme.{0}} [IsAffine T] (f : A →+* Γ(T, ⊤))
    (hf : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f = ⊤) {r a : A} (hr : r ∈ 𝒜 1)
    (ha : a ∈ 𝒜 1) (W : T.Opens)
    (hW : W ≤ Proj.fromOfGlobalSections 𝒜 f hf ⁻¹ᵁ Proj.basicOpen 𝒜 r) {x y : Γ(T, ⊤)}
    (h : f a * x = f r * y) :
    (Proj.fromOfGlobalSections 𝒜 f hf).appLE (Proj.basicOpen 𝒜 r) W hW (ratio 𝒜 hr ha) *
      T.presheaf.map (homOfLE le_top : W ⟶ ⊤).op x =
        T.presheaf.map (homOfLE le_top : W ⟶ ⊤).op y := by sorry
