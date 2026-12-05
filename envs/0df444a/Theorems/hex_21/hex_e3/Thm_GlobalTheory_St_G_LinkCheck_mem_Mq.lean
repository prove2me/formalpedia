-- Prove2me | Theorems.hex_21.hex_e3.Thm_GlobalTheory_St_G_LinkCheck_mem_Mq
-- name    : GlobalTheory.St.G.LinkCheck.mem_Mq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:16:48.954614+00:00
-- url     : https://prove2.me/theorems/21e35442-13de-5eca-8353-cab645662ba4
-- title:
--   Link Check: mem Mq
-- statement:
--   The Link Check construction uses the mem Mq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/LinkUnique.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/LinkUnique.lean#L18-L19

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_78.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LinkUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.UG NumberField IsDedekindDomain Matrix Formalism.L2.SG.HidaSetting Formalism.L2.SG.ColDict
open Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped TensorProduct
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.LinkCheck
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V)
  (ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] Ad D.host.F)

theorem GlobalTheory.St.G.LinkCheck.mem_Mq (x : Fin (D.R.N 0) → D.host.E) : x ∈ Mq wt ↔ (∑ j, x j • qFr wt j) ∈ (VS D).L0 := by sorry
