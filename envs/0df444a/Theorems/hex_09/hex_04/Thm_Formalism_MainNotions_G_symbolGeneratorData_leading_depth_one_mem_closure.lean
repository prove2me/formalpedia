-- Prove2me | Theorems.hex_09.hex_04.Thm_Formalism_MainNotions_G_symbolGeneratorData_leading_depth_one_mem_closure
-- name    : Formalism.MainNotions.G.symbolGeneratorData.leading_depth_one_mem_closure
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:56:11.012932+00:00
-- url     : https://prove2.me/theorems/09044100-a50a-54c7-8635-d97aa9192412
-- title:
--   symbol Generator Data: leading depth one mem closure
-- statement:
--   The symbol Generator Data construction uses the leading depth one mem closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/LeadingDepthOneMemClosure.lean#L86-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/LeadingDepthOneMemClosure.lean#L86-L114

import Definitions.hex_ce.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_FixedSymbolFactorIntegral
import Definitions.hex_1a.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LeadingDepthOneMemClosure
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
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {p n' r K : ℕ} [Fact p.Prime] [NeZero n'] [NeZero r] [NeZero K] {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra (WF p n') O] (X : Ctx p n' r K O)
local notation "PP" => MvPolynomial (TV n' (r + K)) (KK O)

theorem Formalism.MainNotions.G.symbolGeneratorData.leading_depth_one_mem_closure (D : Formalism.BasicNotions.D7) (v : TV n' (r + K)) (hN : IsNormal r v) (hs : v.1 ∈ X.Fr.TT) :
    C (algebraMap O (KK O) X.S.w) * MvPolynomial.X v * X.Ds v.1 ∈
      AddSubmonoid.closure (bc_agen X.S.w X.Fr X.Q X.g 1 0) := by sorry
