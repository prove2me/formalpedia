-- Prove2me | Theorems.hex_39.hex_ca.Thm_GlobalTheory_T_jacquet_multiplicity_drop_zero_blocks
-- name    : GlobalTheory.T.jacquet_multiplicity_drop_zero_blocks
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:13:51.406134+00:00
-- url     : https://prove2.me/theorems/39ca01e3-6e49-5c31-906e-dfd2195bd098
-- title:
--   T: jacquet multiplicity drop zero blocks
-- statement:
--   The T construction uses the jacquet multiplicity drop zero blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetMultiplicityDropZeroBlocksStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetMultiplicityDropZeroBlocksStatement.lean#L10-L11

import Mathlib
import Definitions.hex_00.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityDropZeroBlocks
import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_7d.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DropHom
import Definitions.hex_27.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardBlocksReindexStrictMonoStatement
import Definitions.hex_e2.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorProductDropZeroFactorsStatement
import Definitions.hex_b7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JordanHolderMultiplicityJacquetEqBorelJacquetOfS
import Definitions.hex_44.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityDropZeroBlocksStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.jacquet_multiplicity_drop_zero_blocks : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {r r' N : ℕ} (y : Fin r → IrrGL k) (hd : ∑ a, (y a).1 = N) (o : Fin r' → Fin r), StrictMono o → (∀ j, (y j).1 ≠ 0 → j ∈ Set.range o) → ∀ (hd' : ∑ a, (y (o a)).1 = N) {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V), jm y hd π = jm (fun a => y (o a)) hd' π := by sorry
