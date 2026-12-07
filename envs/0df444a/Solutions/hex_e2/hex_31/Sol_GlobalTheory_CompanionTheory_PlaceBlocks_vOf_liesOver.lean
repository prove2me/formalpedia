-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaceBlocks.vOf_liesOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:47:32.007481+00:00
-- url     : https://prove2.me/submissions/a4f7ec0a-affc-4c10-a75c-fccb2c39cff3

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_3a.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedSatake
import Definitions.hex_6b.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularGroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaceBlocks
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.PlaceBlocks
theorem _root_.solution (w : PlK K) : w.asIdeal.LiesOver (vOf w).asIdeal := ⟨rfl⟩
end GlobalTheory.CompanionTheory.PlaceBlocks
