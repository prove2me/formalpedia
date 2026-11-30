-- Prove2me | Theorems.hex_05.hex_bf.Thm_UpperTheory_V_Fr_Frame_strS_map
-- name    : UpperTheory.V.Fr.Frame.strS_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:49:42.228704+00:00
-- url     : https://prove2.me/theorems/05bf14e7-486c-5859-a4fb-49cf95f023df
-- title:
--   Frame: str S map
-- statement:
--   The Frame construction uses the str S map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/StrYMap.lean#L64-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/StrYMap.lean#L64-L69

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

theorem UpperTheory.V.Fr.Frame.strS_map (f : M →ₗ[k] M') {a : F.G0 → M} (ha : a ∈ F.strS M) : (fun g => f (a g)) ∈ F.strS M' := by sorry
