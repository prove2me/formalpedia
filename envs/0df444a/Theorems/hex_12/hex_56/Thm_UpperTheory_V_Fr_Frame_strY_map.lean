-- Prove2me | Theorems.hex_12.hex_56.Thm_UpperTheory_V_Fr_Frame_strY_map
-- name    : UpperTheory.V.Fr.Frame.strY_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:49:43.188394+00:00
-- url     : https://prove2.me/theorems/1256063b-aaa2-5c74-b02b-ca4c76e4427b
-- title:
--   Frame: str Y map
-- statement:
--   The Frame construction uses the str Y map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/StrYMap.lean#L55-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/StrYMap.lean#L55-L62

import Definitions.hex_f0.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Integral
import Definitions.hex_25.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_StrYMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Fr UpperTheory.V.Fr.Frame
variable {l : ℕ} [Fact l.Prime] {k : Type} [Field k] (F : Frame l k) (M : Type) [AddCommGroup M] [Module k M]
variable {F M} {M' : Type} [AddCommGroup M'] [Module k M']

theorem UpperTheory.V.Fr.Frame.strY_map (f : M →ₗ[k] M') {y : F.G0 → M} (hy : y ∈ F.strY M) : (fun g => f (y g)) ∈ F.strY M' := by sorry
