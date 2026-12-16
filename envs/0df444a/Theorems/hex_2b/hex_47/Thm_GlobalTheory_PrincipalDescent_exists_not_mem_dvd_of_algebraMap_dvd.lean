-- Prove2me | Theorems.hex_2b.hex_47.Thm_GlobalTheory_PrincipalDescent_exists_not_mem_dvd_of_algebraMap_dvd
-- name    : GlobalTheory.PrincipalDescent.exists_not_mem_dvd_of_algebraMap_dvd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:24:59.037615+00:00
-- url     : https://prove2.me/theorems/2b479108-eac5-5692-99c7-03466c3818da
-- title:
--   Principal Descent: exists not mem dvd of algebra Map dvd
-- statement:
--   The Principal Descent construction uses the exists not mem dvd of algebra Map dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlatPrincipalHeightOne.lean#L9-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlatPrincipalHeightOne.lean#L9-L20

import Mathlib
import Definitions.hex_1a.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMemAssociatedOfMapEq
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_8c.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaleCompletionOfDimOneNormal
import Definitions.hex_f1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlatPrincipalHeightOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.PrincipalDescent

theorem GlobalTheory.PrincipalDescent.exists_not_mem_dvd_of_algebraMap_dvd {R : Type} [CommRing R] (P : Ideal R) [P.IsPrime]
    {x y : R}
    (hd : algebraMap R (Localization.AtPrime P) y ∣ algebraMap R (Localization.AtPrime P) x) :
    ∃ s ∉ P, y ∣ s * x := by sorry
