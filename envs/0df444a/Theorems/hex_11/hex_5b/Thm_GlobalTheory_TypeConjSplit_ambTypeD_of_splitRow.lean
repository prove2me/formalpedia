-- Prove2me | Theorems.hex_11.hex_5b.Thm_GlobalTheory_TypeConjSplit_ambTypeD_of_splitRow
-- name    : GlobalTheory.TypeConjSplit.ambTypeD_of_splitRow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:10:52.636663+00:00
-- url     : https://prove2.me/theorems/115bd7b5-2c12-5cea-82b9-c0f54e2c67f3
-- title:
--   Type Conj Split: amb Type D of split Row
-- statement:
--   The Type Conj Split construction uses the amb Type D of split Row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AmbientTypeConjugatePlaceAtSplitPrime.lean#L12-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AmbientTypeConjugatePlaceAtSplitPrime.lean#L12-L25

import Mathlib
import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_f2.hex_c2.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SplitPlaceTypes
import Definitions.hex_76.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitRowAt
import Definitions.hex_30.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EmbTypeUeIffLocalEmbeddingInCMHalfTypeStatement
import Definitions.hex_2e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AmbientTypeConjugatePlaceAtSplitPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.IndefiniteRowSideFullHecke.SplitPlaceTypes
open GlobalTheory GlobalTheory.TypeConjSplit

theorem GlobalTheory.TypeConjSplit.ambTypeD_of_splitRow : ∀ (D : D7) (i : D.nd.Loc) (ep : Bool),
    GlobalTheory.IndefiniteRowSideFullHecke.SplitPlaceTypes.SplitRowPrime D.host (D.nd.l i) → EmbeddingTypes.ambTypeD (D := D) i ep := by sorry
