-- Prove2me | Theorems.hex_31.hex_7c.Thm_Formalism_L2_SG_IntegralApproximation_card_res_le
-- name    : Formalism.L2.SG.IntegralApproximation.card_res_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:59:34.156024+00:00
-- url     : https://prove2.me/theorems/317c4ebe-c4c5-548a-b378-afd51117fad9
-- title:
--   Integral Approximation: card res le
-- statement:
--   The Integral Approximation construction uses the card res le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IntegralApproximation.lean#L86-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IntegralApproximation.lean#L86-L145

import Mathlib
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_e6.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IntegralApproximation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.IntegralApproximation
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {p : HeightOneSpectrum (𝓞 F)}

theorem Formalism.L2.SG.IntegralApproximation.card_res_le (L : Formalism.MainNotions.S.Loc.LocAt F E sig p) :
    Nat.card (IsLocalRing.ResidueField 𝒪[L.Fp]) ≤ Ideal.absNorm p.asIdeal := by sorry
