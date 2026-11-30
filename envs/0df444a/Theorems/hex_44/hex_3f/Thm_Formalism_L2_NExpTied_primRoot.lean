-- Prove2me | Theorems.hex_44.hex_3f.Thm_Formalism_L2_NExpTied_primRoot
-- name    : Formalism.L2.NExpTied.primRoot
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:37:21.379235+00:00
-- url     : https://prove2.me/theorems/443f11e8-35af-5ae5-b455-1c9e897d6433
-- title:
--   NExp Tied: prim Root
-- statement:
--   The NExp Tied construction uses the prim Root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/RingHomOfBaseOrderToFraction.lean#L284-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/RingHomOfBaseOrderToFraction.lean#L284-L287

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_9d.hex_57.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedLevel
import Definitions.hex_cd.hex_39.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ExpDefs
import Definitions.hex_9a.hex_5f.Def_Formalism_SharpRestriction_LevelLetterCocycles_TWSet
import Definitions.hex_19.hex_c2.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingHomOfBaseOrderToFraction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2
open NX
attribute [instance] NExpTied.acgWt NExpTied.modWt NExpTied.fdWt

theorem Formalism.L2.NExpTied.primRoot {D : D7} (T : NExpTied D) (hr : 2 ≤ D.R.r) (i : D.ntw.Tw) (k : Fin 2)
    (v : D.nd.PlG k) : ∃ ζ : FractionRing (D.ntw.O i), IsPrimitiveRoot ζ (D.host.g k) := by sorry
