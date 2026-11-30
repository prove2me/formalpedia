-- Prove2me | Theorems.hex_14.hex_ff.Thm_GlobalTheory_CompanionTheory_ConstTerm_exists_isCompact_sub_mem
-- name    : GlobalTheory.CompanionTheory.ConstTerm.exists_isCompact_sub_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:11:27.138165+00:00
-- url     : https://prove2.me/theorems/14fff96d-5ba9-59a7-bc82-cb931630d064
-- title:
--   Const Term: exists is Compact sub mem
-- statement:
--   The Const Term construction uses the exists is Compact sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableOnFundamentalDomain.lean#L71-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableOnFundamentalDomain.lean#L71-L76

import Definitions.hex_67.hex_6f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_BlockMatrixIdentity_BlockMatOne
import Definitions.hex_f0.hex_70.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AdlEqZeroOfMemNbhd
import Definitions.hex_49.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOnFundamentalDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl PositivityTheory.Affgl.CT Topology Matrix
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConstTerm
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a r : ℕ}
omit [IsTotallyComplex E]

theorem GlobalTheory.CompanionTheory.ConstTerm.exists_isCompact_sub_mem :
    ∃ C : Set (BlockIx a r → Ad E), IsCompact C ∧ ∀ x, ∃ n ∈ ratN E a r, x - n ∈ C := by sorry
