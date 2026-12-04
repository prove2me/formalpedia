-- Prove2me | Theorems.hex_17.hex_43.Thm_P2M_PositivityTheory_SiegelWeilFormula_Densx_zOf_mem__78847f58ab1c
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Densx_zOf_mem__78847f58ab1c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:37:19.058763+00:00
-- url     : https://prove2.me/theorems/17439433-2dd7-5fd2-9f4b-aead779f41ea
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Densx z Of mem  78847f58ab1c: P2 M Positivity Theory Siegel Weil Formula Densx z Of mem  78847f58ab1c
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Densx z Of mem  78847f58ab1c construction uses the P2 M Positivity Theory Siegel Weil Formula Densx z Of mem  78847f58ab1c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelDensities/FormRes.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelDensities/FormRes.lean#L18-L22

import Definitions.hex_e7.hex_aa.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_MassOneCounts_ZOfSurj
import Definitions.hex_c4.hex_e3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilMeasureOfCongruentForm
import Definitions.hex_b9.hex_da.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelDensities_FormRes
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Densx
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain PositivityTheory.SiegelWeilFormula.Gunr PositivityTheory.SiegelWeilFormula.MOne
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_PositivityTheory_SiegelWeilFormula_Densx_zOf_mem__78847f58ab1c {d : ℕ} (b : Module.Basis (Fin d) F E) (v : HeightOneSpectrum (𝓞 F))
    (w : Fin 1 × Fin d → v.adicCompletionIntegers F) : zOf b v w ∈ Rv b v := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Densx».«zOf_mem'» := P2M_PositivityTheory_SiegelWeilFormula_Densx_zOf_mem__78847f58ab1c
