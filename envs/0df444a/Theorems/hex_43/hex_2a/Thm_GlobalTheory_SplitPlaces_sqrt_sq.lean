-- Prove2me | Theorems.hex_43.hex_2a.Thm_GlobalTheory_SplitPlaces_sqrt_sq
-- name    : GlobalTheory.SplitPlaces.sqrt_sq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:21:30.805797+00:00
-- url     : https://prove2.me/theorems/432a8eb8-a0c3-493f-9148-afee14d10ddf
-- title:
--   Split Places: sqrt sq
-- statement:
--   The Split Places construction uses the sqrt sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SplitPrimeImpliesPlacesSplit.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SplitPrimeImpliesPlacesSplit.lean#L14-L15

import Mathlib
import Definitions.hex_f2.hex_c2.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SplitPlaceTypes
import Definitions.hex_ab.hex_cf.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_SplitRowIffOfIsEmpty
import Definitions.hex_81.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinrankMaxUnramifiedSubfieldPadicFinExtPos
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_40.hex_cb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ConjSqrt
import Definitions.hex_09.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPrimeImpliesPlacesSplit
import Theorems.hex_47.hex_13.Thm_GlobalTheory_SplitRowProbe_sqrt_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.FrobeniusOrbits GlobalTheory.IndefiniteRowSideFullHecke.SplitPlaceTypes
open GlobalTheory GlobalTheory.SplitPlaces
variable {R : Ranks} (H : Host R)

theorem GlobalTheory.SplitPlaces.sqrt_sq : (H.sqd) ^ 2 = -(H.d : H.E) := by sorry
