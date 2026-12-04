-- Prove2me | Theorems.hex_1c.hex_21.Thm_Formalism_L2_Col_hostFields_unram
-- name    : Formalism.L2.Col.hostFields_unram
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:00:30.7702+00:00
-- url     : https://prove2.me/theorems/1c217ba4-4cac-50bb-93f0-102103020e49
-- title:
--   Col: host Fields unram
-- statement:
--   The Col construction uses the host Fields unram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseHost.lean#L441-L445
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseHost.lean#L441-L445

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_99.hex_af.Def_Formalism_LocalToGlobal_Divisibility_CoeffLemmas
import Definitions.hex_f5.hex_58.Def_Formalism_LocalToGlobal_UnitaryNorms_RealPl
import Definitions.hex_d8.hex_ad.Def_Formalism_LocalToGlobal_UnitaryNorms_ExistsCycAct
import Definitions.hex_c1.hex_75.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Inertia
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_9a.hex_75.Def_Formalism_LocalToGlobal_Columns_BaseHost
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Host Formalism.L2.DIV Formalism.FrobeniusOrbits

theorem Formalism.L2.Col.hostFields_unram {R : Ranks} (H : Formalism.BasicNotions.Host R) (ι : Qb →+* ℂ) (LL : Fld) [FiniteDimensional ℚ LL] [Normal ℚ LL]
    (hE : H.EQ ≤ LL) (P : HeightOneSpectrum (𝓞 (hostFields H.toHostRaw ι LL hE).E)) :
    ¬ (P.asIdeal.comap (algebraMap (𝓞 (hostFields H.toHostRaw ι LL hE).F) (𝓞 (hostFields H.toHostRaw ι LL hE).E))).map
      (algebraMap (𝓞 (hostFields H.toHostRaw ι LL hE).F) (𝓞 (hostFields H.toHostRaw ι LL hE).E)) ≤ P.asIdeal ^ 2 := by sorry
