-- Prove2me | Theorems.hex_0e.hex_a3.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_LatA_coef_span_f
-- name    : Formalism.L2.SG.Pf.NcReal.JX.NOf.LatA.coef_span_f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:20:30.889139+00:00
-- url     : https://prove2.me/theorems/0ea37597-c9b5-5b07-bd31-12a4f229e9a4
-- title:
--   Lat A: coef span f
-- statement:
--   The Lat A construction uses the coef span f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/MemHermitianStandardLatticeIffPairingIntegral.lean#L61-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/MemHermitianStandardLatticeIffPairingIntegral.lean#L61-L89

import Mathlib
import Definitions.hex_1a.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibAlg
import Definitions.hex_b3.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorIntegrality
import Definitions.hex_84.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MemHermitianStandardLatticeIffPairingIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.NOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.NcReal.JX.NOf.LatA
open Alg
variable {D : D7} (X : HidaSetting D)
local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E

theorem Formalism.L2.SG.Pf.NcReal.JX.NOf.LatA.coef_span_f (y : (VS D).V) (hy : y ∈ latSpanS (fun a => (aaD D a)⁻¹) X.fY) :
    (∀ a, (VS D).hT (X.fY a) y = 0) ∧ (∀ a, (VS D).hT (X.eX a) y ∈ (aaD D a)⁻¹) ∧ pW X y = 0 := by sorry
