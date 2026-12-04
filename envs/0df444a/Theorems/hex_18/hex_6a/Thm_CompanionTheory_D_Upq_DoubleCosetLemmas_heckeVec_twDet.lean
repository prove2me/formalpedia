-- Prove2me | Theorems.hex_18.hex_6a.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_heckeVec_twDet
-- name    : CompanionTheory.D.Upq.DoubleCosetLemmas.heckeVec_twDet
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:12:54.861609+00:00
-- url     : https://prove2.me/theorems/186afbc8-c497-58cc-b610-378f8438c684
-- title:
--   Double Coset Lemmas: hecke Vec tw Det
-- statement:
--   The Double Coset Lemmas construction uses the hecke Vec tw Det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/NeZeroOfIsUnifV.lean#L23-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/NeZeroOfIsUnifV.lean#L23-L32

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

theorem CompanionTheory.D.Upq.DoubleCosetLemmas.heckeVec_twDet (ν : (Cv v)ˣ →* ℂˣ) (ρ : Representation ℂ (GL (Fin n) (Cv v)) V)
    (H : Subgroup (GL (Fin n) (Cv v))) {φ : GL (Fin n) (Cv v) → ℂ} {c : ℂ}
    (h : ∀ g, φ g ≠ 0 → ((ν (GeneralLinearGroup.det g) : ℂˣ) : ℂ) = c) (x : V) :
    heckeVec (twDet ν ρ) H φ x = c • heckeVec ρ H φ x := by sorry
