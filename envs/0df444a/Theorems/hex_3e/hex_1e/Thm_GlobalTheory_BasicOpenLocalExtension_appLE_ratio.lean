-- Prove2me | Theorems.hex_3e.hex_1e.Thm_GlobalTheory_BasicOpenLocalExtension_appLE_ratio
-- name    : GlobalTheory.BasicOpenLocalExtension.appLE_ratio
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T05:33:11.221726+00:00
-- url     : https://prove2.me/theorems/3e1e4f90-78b3-5ed5-9cee-ef4f175613af
-- title:
--   Basic Open Local Extension: app LE ratio
-- statement:
--   The Basic Open Local Extension construction uses the app LE ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemBasicOpenOfMemClosure.lean#L197-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemBasicOpenOfMemClosure.lean#L197-L244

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

theorem GlobalTheory.BasicOpenLocalExtension.appLE_ratio {T : Scheme.{0}} [IsAffine T] (f : A →+* Γ(T, ⊤))
    (hf : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f = ⊤) {r a : A} (hr : r ∈ 𝒜 1)
    (ha : a ∈ 𝒜 1) :
    (Proj.fromOfGlobalSections 𝒜 f hf).appLE (Proj.basicOpen 𝒜 r) (T.basicOpen (f r))
      (Proj.fromOfGlobalSections_preimage_basicOpen 𝒜 f hf one_pos hr).ge (ratio 𝒜 hr ha) *
      algebraMap Γ(T, ⊤) Γ(T, T.basicOpen (f r)) (f r) =
        algebraMap Γ(T, ⊤) Γ(T, T.basicOpen (f r)) (f a) := by sorry
