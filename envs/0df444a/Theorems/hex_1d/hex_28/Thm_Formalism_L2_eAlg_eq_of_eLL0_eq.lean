-- Prove2me | Theorems.hex_1d.hex_28.Thm_Formalism_L2_eAlg_eq_of_eLL0_eq
-- name    : Formalism.L2.eAlg_eq_of_eLL0_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:53:38.511308+00:00
-- url     : https://prove2.me/theorems/1d2888f4-fc0e-54a7-8567-ea7fb42e368f
-- title:
--   L2: e Alg eq of e LL0 eq
-- statement:
--   The L2 construction uses the e Alg eq of e LL0 eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/RingHomOfBaseOrderToFraction.lean#L278-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/RingHomOfBaseOrderToFraction.lean#L278-L282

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

theorem Formalism.L2.eAlg_eq_of_eLL0_eq {R : Ranks} {H : Host R} {what₂ : Rows.Data R} [NumberField what₂.LL] [StarRing what₂.LL]
    {LL0 : IntermediateField ℚ what₂.LL} {N : NData R H what₂} {tw : NTw R H what₂ LL0 N} (Y Y' : NExp R H what₂ LL0 N tw)
    (h : Y.eLL0 = Y'.eLL0) (i : tw.Tw) (b : Bool) : Y.eAlg i b = Y'.eAlg i b := by sorry
