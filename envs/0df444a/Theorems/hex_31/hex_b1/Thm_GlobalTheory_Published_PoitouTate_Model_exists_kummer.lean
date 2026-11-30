-- Prove2me | Theorems.hex_31.hex_b1.Thm_GlobalTheory_Published_PoitouTate_Model_exists_kummer
-- name    : GlobalTheory.Published.PoitouTate.Model.exists_kummer
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:24:23.397048+00:00
-- url     : https://prove2.me/theorems/31b18ddc-748a-4b5e-b255-9582ed7a7275
-- title:
--   Model: exists kummer
-- statement:
--   The Model construction uses the exists kummer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/CardH2GaussianField.lean#L48-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/CardH2GaussianField.lean#L48-L115

import Mathlib
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_0a.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CardH2GaussianField_d26bba19cb1ae273
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.PoitouTate GlobalTheory.Published.PoitouTate.Model

theorem GlobalTheory.Published.PoitouTate.Model.exists_kummer {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] {l : ℕ} [hl : Fact l.Prime] {r : ℕ} {ζ : Ω} (hζ : IsPrimitiveRoot ζ (l ^ r))
    (A : ValuationSubring Ω) (v : HeightOneSpectrum (𝓞 F))
    (χ : Dec (F := F) A → ZMod (l ^ r)) (hχ : ∀ g h, χ (g * h) = χ g + χ h) (hc : Continuous χ) :
    ∃ (ϖ : 𝓞 F) (y : Ω) (κ : Dec (F := F) A → ZMod (l ^ r)) (z : Z2 (muLoc F l r A)),
      ϖ ∈ v.asIdeal ∧ ϖ ∉ v.asIdeal ^ 2 ∧ y ^ (l ^ r) = algebraMap F Ω (ϖ : F) ∧
      (∀ g : Dec (F := F) A, (g : G F Ω) y = ζ ^ (κ g).val * y) ∧
      ∀ g h, z.1 (g, h) = κ g * χ h := by sorry
