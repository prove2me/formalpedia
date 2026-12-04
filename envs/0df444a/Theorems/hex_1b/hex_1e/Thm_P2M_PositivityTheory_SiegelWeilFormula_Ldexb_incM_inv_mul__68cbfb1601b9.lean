-- Prove2me | Theorems.hex_1b.hex_1e.Thm_P2M_PositivityTheory_SiegelWeilFormula_Ldexb_incM_inv_mul__68cbfb1601b9
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Ldexb_incM_inv_mul__68cbfb1601b9
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:56:34.751099+00:00
-- url     : https://prove2.me/theorems/1b1e4eed-1351-53eb-8c23-8402b35379f2
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Ldexb inc M inv mul  68cbfb1601b9: P2 M Positivity Theory Siegel Weil Formula Ldexb inc M inv mul  68cbfb1601b9
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Ldexb inc M inv mul  68cbfb1601b9 construction uses the P2 M Positivity Theory Siegel Weil Formula Ldexb inc M inv mul  68cbfb1601b9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalUnitExistence/InclusionFromRowsIdentityZero.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalUnitExistence/InclusionFromRowsIdentityZero.lean#L28-L29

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

theorem P2M_PositivityTheory_SiegelWeilFormula_Ldexb_incM_inv_mul__68cbfb1601b9 {ι : Type} [Fintype ι] [DecidableEq ι] (b : GL ι E) : incM F (b⁻¹).1 * incM F b.1 = 1 := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Ldexb».«incM_inv_mul'» := P2M_PositivityTheory_SiegelWeilFormula_Ldexb_incM_inv_mul__68cbfb1601b9
