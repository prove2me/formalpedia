-- Prove2me | Theorems.hex_3e.hex_85.Thm_GlobalTheory_etale_away_of_isEtaleAt_off_submonoid
-- name    : GlobalTheory.etale_away_of_isEtaleAt_off_submonoid
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:12:20.383081+00:00
-- url     : https://prove2.me/theorems/3e85f946-0920-51b1-8be5-371b692cb757
-- title:
--   Global Theory: etale away of is Etale At off submonoid
-- statement:
--   The Global Theory construction uses the etale away of is Etale At off submonoid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleAwayOfIsEtaleAtOffSubmonoid.lean#L14-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleAwayOfIsEtaleAtOffSubmonoid.lean#L14-L40

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_d5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureFiniteEtale
import Definitions.hex_56.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointAtZero
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodIffEtaleAt
import Definitions.hex_63.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZmodTorsorExistsPointFiniteSeparable
import Definitions.hex_6e.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalizationAtPrimeIsDomainIsIntegrallyClos
import Definitions.hex_08.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleAwayOfIsEtaleAtOffSubmonoid
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
open GlobalTheory

theorem GlobalTheory.etale_away_of_isEtaleAt_off_submonoid :
  ∀ (R C : Type) [CommRing R] [CommRing C] [Algebra R C] [Algebra.FinitePresentation R C]
    (M : Submonoid R),
    (∀ (Q : Ideal C) [Q.IsPrime], (∀ m ∈ M, algebraMap R C m ∉ Q) → Algebra.IsEtaleAt R Q) →
    ∃ m ∈ M, Algebra.Etale R (Localization.Away (algebraMap R C m)) := by sorry
