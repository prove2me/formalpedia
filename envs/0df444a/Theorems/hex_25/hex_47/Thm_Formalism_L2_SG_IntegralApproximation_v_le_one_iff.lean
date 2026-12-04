-- Prove2me | Theorems.hex_25.hex_47.Thm_Formalism_L2_SG_IntegralApproximation_v_le_one_iff
-- name    : Formalism.L2.SG.IntegralApproximation.v_le_one_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:55:30.678696+00:00
-- url     : https://prove2.me/theorems/25472bca-4cec-5162-8c90-99e03bda5dbe
-- title:
--   Integral Approximation: v le one iff
-- statement:
--   The Integral Approximation construction uses the v le one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IntegralApproximation.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IntegralApproximation.lean#L20-L23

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

theorem Formalism.L2.SG.IntegralApproximation.v_le_one_iff (L : Formalism.MainNotions.S.Loc.LocAt F E sig p) (x : F) :
    valuation L.Fp (L.ιF x) ≤ 1 ↔ p.valuation F x ≤ 1 := by sorry
