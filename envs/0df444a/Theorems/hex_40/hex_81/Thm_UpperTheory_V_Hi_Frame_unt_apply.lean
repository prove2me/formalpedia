-- Prove2me | Theorems.hex_40.hex_81.Thm_UpperTheory_V_Hi_Frame_unt_apply
-- name    : UpperTheory.V.Hi.Frame.unt_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:36:23.865734+00:00
-- url     : https://prove2.me/theorems/40811497-f2b5-4263-855f-d8a7066a92d0
-- title:
--   Frame: unt apply
-- statement:
--   The Frame construction uses the unt apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/CtrlDefs.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/CtrlDefs.lean#L25-L26

import Definitions.hex_1d.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_ContinuousTorusCharacter
import Definitions.hex_41.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_CtrlDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Matrix
open UpperTheory UpperTheory.V UpperTheory.V.Hi
open UpperTheory.V.Hi.Frame
variable {Γ Ga Gp : Type} [Group Γ] [Group Ga] [Group Gp] (X : Frame Γ Ga Gp) {Ω : Type} [Field Ω]
  {O : Type} [CommRing O] [IsLocalRing O] [Algebra O Ω] (m : ℕ) (W : WtRep X.I O Ω)

theorem UpperTheory.V.Hi.Frame.unt_apply (F : Fin m → X.Fn Ω (W.d + 1)) (i : Fin m) (g : Ga × Gp) :
    X.unt m W F i g = ((W.ξ g.2)⁻¹).val *ᵥ F i g := by sorry
