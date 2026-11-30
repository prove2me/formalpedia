-- Prove2me | Theorems.hex_3a.hex_ca.Thm_Formalism_L2_Pj_ramIdx_nonneg_of_isOver
-- name    : Formalism.L2.Pj.ramIdx_nonneg_of_isOver
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:46:34.120052+00:00
-- url     : https://prove2.me/theorems/3aca5b9c-b932-5705-b2cc-efc1db36ed25
-- title:
--   Pj: ram Idx nonneg of is Over
-- statement:
--   The Pj construction uses the ram Idx nonneg of is Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/CompTieA.lean#L11-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/CompTieA.lean#L11-L24

import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_c1.hex_95.Def_Formalism_LocalToGlobal_ProjectiveLattices_NonnegIffOfLiesTotal
import Definitions.hex_ba.hex_5b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegularityR2Quotient
import Definitions.hex_e0.hex_d4.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompTieA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.T0

theorem Formalism.L2.Pj.ramIdx_nonneg_of_isOver {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
    {v : AddValuation Ω (WithTop ℤ)} {la : HeightOneSpectrum (𝓞 K)} (h : IsOver (K := K) v la) :
    0 ≤ ramIdx v la := by sorry
