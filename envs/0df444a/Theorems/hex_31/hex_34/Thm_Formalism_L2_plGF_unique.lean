-- Prove2me | Theorems.hex_31.hex_34.Thm_Formalism_L2_plGF_unique
-- name    : Formalism.L2.plGF_unique
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:36:00.676427+00:00
-- url     : https://prove2.me/theorems/31349861-390c-5b70-bb27-e7fb612d51a4
-- title:
--   L2: pl GF unique
-- statement:
--   The L2 construction uses the pl GF unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/TwoPowS0EqTwoPartModulus.lean#L331-L334
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/TwoPowS0EqTwoPartModulus.lean#L331-L334

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_07.hex_f0.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TwoPowS0EqTwoPartModulus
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

theorem Formalism.L2.plGF_unique (D : D7) (k : Fin 2) (v : D.nd.PlG k)
    (u : HeightOneSpectrum (𝓞 (maximalRealSubfield D.host.E))) (h : NG.OverPl (D.naut.plGw k v) u) :
    u = plGF D k v := by sorry
