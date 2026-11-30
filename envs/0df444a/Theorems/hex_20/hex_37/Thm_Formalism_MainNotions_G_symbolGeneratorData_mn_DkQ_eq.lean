-- Prove2me | Theorems.hex_20.hex_37.Thm_Formalism_MainNotions_G_symbolGeneratorData_mn_DkQ_eq
-- name    : Formalism.MainNotions.G.symbolGeneratorData.mn_DkQ_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:48:08.320685+00:00
-- url     : https://prove2.me/theorems/203761fd-dfba-41a2-8edb-8c010c839302
-- title:
--   symbol Generator Data: mn Dk Q eq
-- statement:
--   The symbol Generator Data construction uses the mn Dk Q eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/LeadingDepthOneMemClosure.lean#L116-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/LeadingDepthOneMemClosure.lean#L116-L119

import Definitions.hex_ce.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_FixedSymbolFactorIntegral
import Definitions.hex_1a.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LeadingDepthOneMemClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {p n' r K : ℕ} [Fact p.Prime] [NeZero n'] [NeZero r] [NeZero K] {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra (WF p n') O] (X : Ctx p n' r K O)
local notation "PP" => MvPolynomial (TV n' (r + K)) (KK O)

theorem Formalism.MainNotions.G.symbolGeneratorData.mn_DkQ_eq : X.DkQ = ∏ s ∈ X.Fr.TT, X.Ds s ^ ((r + K) * X.Q) := by sorry
