-- Prove2me | Theorems.hex_13.hex_6e.Thm_UpperTheory_Gal_KunnethLefschetz_Di_diagSq_holds
-- name    : UpperTheory.Gal.KunnethLefschetz.Di.diagSq_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:13:55.59285+00:00
-- url     : https://prove2.me/theorems/136eb61e-eb53-5236-9dc7-7cbb239741bb
-- title:
--   Di: diag Sq holds
-- statement:
--   The Di construction uses the diag Sq holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/DiagonalPullbacks/PDiagSq.lean#L55-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/DiagonalPullbacks/PDiagSq.lean#L55-L73

import Definitions.hex_94.hex_7a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_DiagonalPullbacks_ProjectiveBundleFormulaTorsion
import Definitions.hex_da.hex_a3.Def_Development_EtaleCohomology_EtaleTrace_FrobTraceOf
import Definitions.hex_46.hex_d1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_DiagonalPullbacks_PDiagSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.EtaleTrace
open scoped TensorProduct
open UpperTheory UpperTheory.Gal UpperTheory.Gal.KunnethLefschetz UpperTheory.Gal.KunnethLefschetz.Di
variable {l : ℕ} [Fact l.Prime] {k : Type} [Field k]

theorem UpperTheory.Gal.KunnethLefschetz.Di.diagSq_holds : DiagSq := by sorry
