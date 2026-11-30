-- Prove2me | Theorems.hex_2a.hex_de.Thm_Formalism_MainNotions_G_ColumnFamilies_evalSpec_rename_embedding_eq_self
-- name    : Formalism.MainNotions.G.ColumnFamilies.evalSpec_rename_embedding_eq_self
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:01:46.269431+00:00
-- url     : https://prove2.me/theorems/2adee499-0b35-5361-a39c-2b114c33efbc
-- title:
--   Column Families: eval Spec rename embedding eq self
-- statement:
--   The Column Families construction uses the eval Spec rename embedding eq self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/IsotypicSumInfStandardWordsOutsideEqBot.lean#L193-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/IsotypicSumInfStandardWordsOutsideEqBot.lean#L193-L201

import Definitions.hex_20.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_GlOperatorsFormRepresentation
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Definitions.hex_78.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_FormalSeriesConditionsB1ToB4
import Definitions.hex_7e.hex_42.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_IsotypicSumInfStandardWordsOutsideEqBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints Formalism.MainNotions.LemmaBAlt
variable {F : Type} [Field F] {N m m' k : ℕ}

theorem Formalism.MainNotions.G.ColumnFamilies.evalSpec_rename_embedding_eq_self (e : Fin m → Fin k) (dcd : Fin k → Option (Fin m)) (hd1 : ∀ a, dcd (e a) = some a)
    (y : Fin N × Fin k → F) (f : MvPolynomial (Fin N × Fin m) F) :
    Tev dcd y (rename (fun v : Fin N × Fin m => (v.1, e v.2)) f) = f := by sorry
