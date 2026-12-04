-- Prove2me | Theorems.hex_43.hex_57.Thm_GlobalTheory_MemLoc_AwayT_away_of_injective
-- name    : GlobalTheory.MemLoc.AwayT.away_of_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:57:38.998344+00:00
-- url     : https://prove2.me/theorems/43572d6c-e41a-5130-8ae4-1b5e30b5318a
-- title:
--   Away T: away of injective
-- statement:
--   The Away T construction uses the away of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AwayOfInjective.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AwayOfInjective.lean#L13-L17

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_26.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BcrisEqAcrisLocalizationPeriodTStatement
import Definitions.hex_f1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsField
import Definitions.hex_f5.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisToBdRPlusInjective
import Definitions.hex_29.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineTIsUnitBcrisAndUniformizerBdRPlus
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AwayOfInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.AwayT

theorem GlobalTheory.MemLoc.AwayT.away_of_injective {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (t : R)
    (hu : IsUnit (algebraMap R S t))
    (hs : ∀ b : S, ∃ (r : ℕ) (x : R), b * algebraMap R S t ^ r = algebraMap R S x)
    (hi : Function.Injective (algebraMap R S)) : IsLocalization.Away t S := by sorry
