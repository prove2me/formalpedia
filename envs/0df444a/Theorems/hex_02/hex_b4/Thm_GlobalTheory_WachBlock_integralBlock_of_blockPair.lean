-- Prove2me | Theorems.hex_02.hex_b4.Thm_GlobalTheory_WachBlock_integralBlock_of_blockPair
-- name    : GlobalTheory.WachBlock.integralBlock_of_blockPair
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:20:41.207773+00:00
-- url     : https://prove2.me/theorems/02b4d712-6cfe-57bd-a749-3d56d13ee8e7
-- title:
--   Wach Block: integral Block of block Pair
-- statement:
--   The Wach Block construction uses the integral Block of block Pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCrystallineBlockDataOfReductionPair.lean#L21-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCrystallineBlockDataOfReductionPair.lean#L21-L86

import Mathlib
import Definitions.hex_c4.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralBlock
import Definitions.hex_6c.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaximalIdealIffNormLtOne
import Definitions.hex_c9.hex_6d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocE
import Definitions.hex_8e.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonFiniteExtensionGaloisRepsCharactersStatement
import Definitions.hex_d5.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjIntegralGaloisRepStatement
import Definitions.hex_03.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankDdREqOfEquiv
import Definitions.hex_4b.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormGaloisCharacterPadicAlgClosureEqOneStatement
import Definitions.hex_5c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftIntSpec
import Definitions.hex_d9.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStableCharacterFlagOfCharpolyFactorStatement
import Definitions.hex_a9.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralFlagLiftOfResidue
import Definitions.hex_e7.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCrystallineBlockDataOfReductionPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.ExpFrame Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N ReciprocityTheory.Gal Formalism.ConjugateSelfDual Polynomial
open GlobalTheory GlobalTheory.WachBlock

theorem GlobalTheory.WachBlock.integralBlock_of_blockPair : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime] (n t : ℕ) (J : (E →+* PadicAlgCl l) → Fin n → ℤ) (bot : (E →+* PadicAlgCl l) → ℤ), BlockPair E Ω l n t J bot → GlobalTheory.WachBlock.IntegralBlock E Ω l n t J bot := by sorry
