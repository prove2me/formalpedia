-- Prove2me | Theorems.hex_0e.hex_c3.Thm_P2M_PositivityTheory_SiegelWeilFormula_KAway_smul_toBlocks___c8a90612ad07
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KAway_smul_toBlocks___c8a90612ad07
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:02:59.083079+00:00
-- url     : https://prove2.me/theorems/0ec33817-809a-5f28-8afc-a9d2cbd47329
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KAway smul to Blocks   c8a90612ad07: P2 M Positivity Theory Siegel Weil Formula KAway smul to Blocks   c8a90612ad07
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KAway smul to Blocks   c8a90612ad07 construction uses the P2 M Positivity Theory Siegel Weil Formula KAway smul to Blocks   c8a90612ad07 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AwayActions/InFrameInvOf.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AwayActions/InFrameInvOf.lean#L21-L22

import Definitions.hex_dd.hex_1a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AwayActions_IsUnitDetInFrame
import Definitions.hex_25.hex_f2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AwayActions_Imports
import Definitions.hex_68.hex_70.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AwayActions_SigmaSigma
import Definitions.hex_1a.hex_33.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AwayActions_InFrameInvOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KAway
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_PositivityTheory_SiegelWeilFormula_KAway_smul_toBlocks___c8a90612ad07 {n : ℕ} (e : AF F) (X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (AE F E)) :
    (e • X).toBlocks₁₂ = e • X.toBlocks₁₂ := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KAway».«smul_toBlocks₁₂» := P2M_PositivityTheory_SiegelWeilFormula_KAway_smul_toBlocks___c8a90612ad07
