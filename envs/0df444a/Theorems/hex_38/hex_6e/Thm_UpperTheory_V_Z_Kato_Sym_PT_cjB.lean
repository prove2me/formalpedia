-- Prove2me | Theorems.hex_38.hex_6e.Thm_UpperTheory_V_Z_Kato_Sym_PT_cjB
-- name    : UpperTheory.V.Z.Kato.Sym.PT.cjB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:59:08.714189+00:00
-- url     : https://prove2.me/theorems/386e2546-98fd-42a1-952f-a5c1f6784d55
-- title:
--   PT: cj B
-- statement:
--   The PT construction uses the cj B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/SymmetricPowerSymbols/UniformizerIntegrality/FixInv.lean#L67-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/SymmetricPowerSymbols/UniformizerIntegrality/FixInv.lean#L67-L84

import Definitions.hex_b7.hex_ee.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_UniformizerIntegrality_PtTopOf
import Definitions.hex_ae.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_CycSpec
import Definitions.hex_91.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_UniformizerIntegrality_FixInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.V.Z.Kato.Sym UpperTheory.V.Z.Kato.Sym.PT
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Kato UpperTheory.V.Z.Kato.Sym UpperTheory.V.Z.Kato.Sym.PT
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
attribute [local instance] algMdl

theorem UpperTheory.V.Z.Kato.Sym.PT.cjB : CjB := by sorry
