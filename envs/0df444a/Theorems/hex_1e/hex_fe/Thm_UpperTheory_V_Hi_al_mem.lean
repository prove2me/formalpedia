-- Prove2me | Theorems.hex_1e.hex_fe.Thm_UpperTheory_V_Hi_al_mem
-- name    : UpperTheory.V.Hi.al_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:20:54.396643+00:00
-- url     : https://prove2.me/theorems/1efe2715-cdf3-5092-b570-2f968f1114fd
-- title:
--   Hi: al mem
-- statement:
--   The Hi construction uses the al mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/TcAnti.lean#L114-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/TcAnti.lean#L114-L118

import Definitions.hex_1d.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_ContinuousTorusCharacter
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_34.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_TcAnti
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix ValuativeRel GlobalTheory.SmGL GlobalTheory.SplitWeil
open UpperTheory UpperTheory.V UpperTheory.V.Hi
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ)

theorem UpperTheory.V.Hi.al_mem (j : ℕ) : al k n j ∈ (glData k n).P := by sorry
