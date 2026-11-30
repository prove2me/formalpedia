-- Prove2me | Theorems.hex_2e.hex_f9.Thm_P2M_GlobalTheory_St_G_InkLoc_cast_ne_zero__a5af7187e634
-- name    : P2M_GlobalTheory_St_G_InkLoc_cast_ne_zero__a5af7187e634
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:19:52.398362+00:00
-- url     : https://prove2.me/theorems/2ef96638-25b3-4bd9-bbd0-d6d8127ca404
-- title:
--   P2 M Global Theory St G Ink Loc cast ne zero  a5af7187e634: P2 M Global Theory St G Ink Loc cast ne zero  a5af7187e634
-- statement:
--   The P2 M Global Theory St G Ink Loc cast ne zero  a5af7187e634 construction uses the P2 M Global Theory St G Ink Loc cast ne zero  a5af7187e634 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicLatticeFrameConditionCharacterLocal.lean#L373-L376
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicLatticeFrameConditionCharacterLocal.lean#L373-L376

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralExtensionFiniteAdelesBasicProperties
import Definitions.hex_9a.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemAdelicSpanOfLatticeIffForallPlace
import Definitions.hex_d1.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeCarryIffForallPlace
import Definitions.hex_8f.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeFrameConditionCharacterLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
open Formalism.UG.P
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.InkLoc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable {σ : E →ₐ[F] E} {J : Matrix (Fin n) (Fin n) E} {k : ℕ} {gp : Fin 2 → ℕ}
  {L : Submodule (𝓞 E) (Fin n → E)}

theorem P2M_GlobalTheory_St_G_InkLoc_cast_ne_zero__a5af7187e634 (g : ℕ) (hg : g ≠ 0) : (g : 𝓞 F) ≠ 0 := by sorry

alias «GlobalTheory».«St».«G».«InkLoc».«cast_ne_zero'» := P2M_GlobalTheory_St_G_InkLoc_cast_ne_zero__a5af7187e634
