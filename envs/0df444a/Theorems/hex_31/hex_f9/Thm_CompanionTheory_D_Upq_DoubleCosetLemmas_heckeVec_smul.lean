-- Prove2me | Theorems.hex_31.hex_f9.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_heckeVec_smul
-- name    : CompanionTheory.D.Upq.DoubleCosetLemmas.heckeVec_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:13:07.051954+00:00
-- url     : https://prove2.me/theorems/31f910f6-555e-5f88-a0e8-4e06dda6eac7
-- title:
--   Double Coset Lemmas: hecke Vec smul
-- statement:
--   The Double Coset Lemmas construction uses the hecke Vec smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/NeZeroOfIsUnifV.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/NeZeroOfIsUnifV.lean#L19-L21

import Definitions.hex_14.hex_8c.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_ExtendedCharacterCongrOfTame
import Definitions.hex_43.hex_fa.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_NeZeroOfIsUnifV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.DoubleCosetLemmas
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.LFun GlobalTheory.CompanionTheory.Ipf.Val
open GlobalTheory.CompanionTheory.QL (bAA bAD bDA bDD chi0 pEl)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {n : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V]

theorem CompanionTheory.D.Upq.DoubleCosetLemmas.heckeVec_smul {G : Type} [Group G] (ρ : Representation ℂ G V) (H : Subgroup G) (c : ℂ)
    (φ : G → ℂ) (x : V) : heckeVec ρ H (fun g => c * φ g) x = c • heckeVec ρ H φ x := by sorry
