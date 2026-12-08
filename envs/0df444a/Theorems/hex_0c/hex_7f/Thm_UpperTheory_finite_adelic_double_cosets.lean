-- Prove2me | Theorems.hex_0c.hex_7f.Thm_UpperTheory_finite_adelic_double_cosets
-- name    : UpperTheory.finite_adelic_double_cosets
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T21:15:07.144571+00:00
-- url     : https://prove2.me/theorems/0c7f0af2-1ee3-5e7d-98c3-60cf4fe8554e
-- title:
--   Upper Theory: finite adelic double cosets
-- statement:
--   The Upper Theory construction uses the finite adelic double cosets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/FiniteAdelicDoubleCosets.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/FiniteAdelicDoubleCosets.lean#L13-L21

import Definitions.hex_ca.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HomologyRank_RankHomology
import Definitions.hex_c0.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdeleClassFiniteness_BorelGL
import Definitions.hex_73.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdeleClassFiniteness_LatticeIdealNonzero
import Definitions.hex_3c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IwasawaDecompositionFiniteAdelesGLStatement
import Definitions.hex_36.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StrongApproximationUpperUnitriangularFiniteAdeleStatement
import Definitions.hex_ab.hex_c1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_FiniteAdelicDoubleCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep

theorem UpperTheory.finite_adelic_double_cosets :
    UpperTheory.V.Af.CohB.FinDC := by sorry
