-- Prove2me | Theorems.hex_09.hex_5a.Thm_PositivityTheory_SiegelWeilFormula_KFPB_deg_linP
-- name    : PositivityTheory.SiegelWeilFormula.KFPB.deg_linP
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T12:16:53.995967+00:00
-- url     : https://prove2.me/theorems/095adafe-d326-5a44-9767-2c3cea6a0ea8
-- title:
--   KFPB: deg lin P
-- statement:
--   The KFPB construction uses the deg lin P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/PolynomialGaussianIntegrals/IntegrablePolyGauss.lean#L119-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/PolynomialGaussianIntegrals/IntegrablePolyGauss.lean#L119-L126

import Mathlib
import Definitions.hex_c6.hex_f4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_IntgPowQuad
import Definitions.hex_f3.hex_18.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_PolynomialGaussianIntegrals_IntegrablePolyGauss
import Theorems.hex_19.hex_fc.Thm_PositivityTheory_SiegelWeilFormula_KLI_J_eq
import Theorems.hex_f5.hex_9b.Thm_PositivityTheory_SiegelWeilFormula_KLI_J_zero
import Theorems.hex_18.hex_7e.Thm_PositivityTheory_SiegelWeilFormula_KLI_intg_pow_quad
import Theorems.hex_bc.hex_12.Thm_PositivityTheory_SiegelWeilFormula_KLI_pk_deg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped FourierTransform
open MeasureTheory Complex MvPolynomial
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KFPB
open PositivityTheory.SiegelWeilFormula.KLI (J pk J_eq J_zero intg_pow_quad pk_deg)
variable {ι : Type} [Fintype ι]
omit [Fintype ι]

theorem PositivityTheory.SiegelWeilFormula.KFPB.deg_linP (i : ι) (a : ℂ) (p : Polynomial ℂ) : (linP i a p).totalDegree ≤ p.natDegree := by sorry
