-- Prove2me | Theorems.hex_2c.hex_d8.Thm_GlobalTheory_PoitouTateConj_conjCompatible
-- name    : GlobalTheory.PoitouTateConj.conjCompatible
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:51:44.184522+00:00
-- url     : https://prove2.me/theorems/2cd8e3f6-278c-496f-b105-3a9ebd68d389
-- title:
--   Poitou Tate Conj: conj Compatible
-- statement:
--   The Poitou Tate Conj construction uses the conj Compatible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PoitouTateDualityOfNormalised.lean#L142-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PoitouTateDualityOfNormalised.lean#L142-L221

import Mathlib
import Definitions.hex_c6.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNormalised_a407f4592f87c8cd
import Definitions.hex_0a.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CardH2GaussianField_d26bba19cb1ae273
import Definitions.hex_1b.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PoitouTateDualityOfNormalised
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Pointwise
open GlobalTheory GlobalTheory.PoitouTateConj
open GlobalTheory.Published GlobalTheory.Published.PoitouTate
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
  {l : ℕ} [hl : Fact l.Prime] {r : ℕ}

theorem GlobalTheory.PoitouTateConj.conjCompatible (hr : 0 < r) {ζ : Ω} (hζ : IsPrimitiveRoot ζ (l ^ r)) {inv : InvFam F Ω l r}
    (h : ∀ (A : ValuationSubring Ω) (v : HeightOneSpectrum (𝓞 F)), IsPlaceOver A v →
      Function.Bijective (inv A) ∧ IsNormalised ζ A v (inv A)) :
    ConjCompatible ζ inv := by sorry
