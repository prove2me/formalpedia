-- Prove2me | Theorems.hex_1f.hex_91.Thm_Formalism_L2_sOf_unique
-- name    : Formalism.L2.sOf_unique
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:20:26.23674+00:00
-- url     : https://prove2.me/theorems/1f91d006-3366-575b-a761-374adbb906fb
-- title:
--   L2: s Of unique
-- statement:
--   The L2 construction uses the s Of unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/TwoPowS0EqTwoPartModulus.lean#L381-L384
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/TwoPowS0EqTwoPartModulus.lean#L381-L384

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_07.hex_f0.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TwoPowS0EqTwoPartModulus
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain ReciprocityTheory.Gal
open Formalism Formalism.L2

theorem Formalism.L2.sOf_unique (D : D7) (i : D.nd.Loc) (s : D.what₂.O →+* D.nd.O i)
    (hs : ∀ y, algebraMap (D.nd.O i) (FractionRing (D.nd.O i)) (s y) = D.nd.embK i (D.what₂.OtoLL y)) :
    s = sOf D i := by sorry
