-- Prove2me | Theorems.hex_26.hex_5e.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_un_add_sm
-- name    : CompanionTheory.D.Upq.DoubleCosetLemmas.un_add_sm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:46:08.602962+00:00
-- url     : https://prove2.me/theorems/265ea2fb-ec09-59d6-a119-1ac788c22127
-- title:
--   Double Coset Lemmas: un add sm
-- statement:
--   The Double Coset Lemmas construction uses the un add sm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/LocLaw.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/LocLaw.lean#L22-L27

import Definitions.hex_92.hex_ca.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_LocSets
import Definitions.hex_1a.hex_10.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_LocLaw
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
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.LFun GlobalTheory.CompanionTheory.Ipf.Val MeasureTheory
open GlobalTheory.CompanionTheory.QL (bAA bAD bDA bDD chi0 pEl instMeasMat)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {r d c : ℕ}
  {δ : (Cv v)ˣ →* ℂˣ}

theorem CompanionTheory.D.Upq.DoubleCosetLemmas.un_add_sm (hδ : IsTame v δ) {n : ℕ} {x s : Matrix (Fin n) (Fin n) (Cv v)} (hx : UnM x)
    (hs : SmM s) : UnM (x + s) ∧ chi0 δ (x + s).det = chi0 δ x.det := by sorry
