-- Prove2me | Theorems.hex_1e.hex_a8.Thm_P2M_PositivityTheory_SiegelWeilFormula_Ldexb_incM_mul__3fb9eb568002
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Ldexb_incM_mul__3fb9eb568002
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:56:37.821424+00:00
-- url     : https://prove2.me/theorems/1ea873f0-d299-5a9a-b0de-9391e40801ba
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Ldexb inc M mul  3fb9eb568002: P2 M Positivity Theory Siegel Weil Formula Ldexb inc M mul  3fb9eb568002
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Ldexb inc M mul  3fb9eb568002 construction uses the P2 M Positivity Theory Siegel Weil Formula Ldexb inc M mul  3fb9eb568002 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalUnitExistence/InclusionFromRowsIdentityZero.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalUnitExistence/InclusionFromRowsIdentityZero.lean#L16-L17

import Definitions.hex_5a.hex_07.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_LdExOfLeaves
import Definitions.hex_3f.hex_93.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalUnitExistence_InclusionFromRowsIdentityZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ldexb
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n : ℕ} {Y : Spc F E n}
omit [NumberField E]

theorem P2M_PositivityTheory_SiegelWeilFormula_Ldexb_incM_mul__3fb9eb568002 {α β γ : Type} [Fintype β] (X : Matrix α β E) (Z : Matrix β γ E) :
    incM F (X * Z) = incM F X * incM F Z := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Ldexb».«incM_mul'» := P2M_PositivityTheory_SiegelWeilFormula_Ldexb_incM_mul__3fb9eb568002
