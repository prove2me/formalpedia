-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Published.bernsteinZelevinskyFiniteness
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T00:29:16.543708+00:00
-- url     : https://prove2.me/submissions/77799e14-a8dd-4469-9c3e-8426f91988b7

import Mathlib
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_85.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IrreducibleSmoothAdmissibleGLStatement
import Definitions.hex_ce.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_JacquetModuleFiniteLengthStatement
import Definitions.hex_db.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ParabolicInductionFiniteLengthStatement
import Definitions.hex_ca.hex_df.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ParabolicInductionContragredientStatement
import Definitions.hex_8f.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BernsteinZelevinskyFiniteness
import Theorems.hex_09.hex_fc.Thm_GlobalTheory_T_irreducible_smooth_admissible_GL
import Theorems.hex_0e.hex_0f.Thm_GlobalTheory_T_jacquet_module_finite_length
import Theorems.hex_5d.hex_b3.Thm_GlobalTheory_T_parabolic_induction_contragredient
import Theorems.hex_6a.hex_46.Thm_GlobalTheory_T_parabolic_induction_finite_length


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Published
namespace GlobalTheory.CompanionTheory.Published
theorem _root_.solution : GlobalTheory.Published.BernsteinZelevinskyFiniteness :=
  fun k _ _ _ _ => ⟨GlobalTheory.T.irreducible_smooth_admissible_GL k, GlobalTheory.T.jacquet_module_finite_length k, GlobalTheory.T.parabolic_induction_finite_length k, GlobalTheory.T.parabolic_induction_contragredient k⟩
end GlobalTheory.CompanionTheory.Published
