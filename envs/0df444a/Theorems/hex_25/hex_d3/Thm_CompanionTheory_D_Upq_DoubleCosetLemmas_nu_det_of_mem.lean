-- Prove2me | Theorems.hex_25.hex_d3.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_nu_det_of_mem
-- name    : CompanionTheory.D.Upq.DoubleCosetLemmas.nu_det_of_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:13:07.447017+00:00
-- url     : https://prove2.me/theorems/25d33e50-301c-5794-a2b6-1a4cdb5a7ed7
-- title:
--   Double Coset Lemmas: nu det of mem
-- statement:
--   The Double Coset Lemmas construction uses the nu det of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/NeZeroOfIsUnifV.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/NeZeroOfIsUnifV.lean#L43-L47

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
variable {ν : (Cv v)ˣ →* ℂˣ} {z : ℂˣ}

theorem CompanionTheory.D.Upq.DoubleCosetLemmas.nu_det_of_mem (hν : ¬ IsRam v ν) {k : GL (Fin n) (Cv v)} (hk : k ∈ KGL v n) :
    ν (GeneralLinearGroup.det k) = 1 := by sorry
