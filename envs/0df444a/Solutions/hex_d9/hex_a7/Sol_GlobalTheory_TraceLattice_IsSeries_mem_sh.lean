-- Prove2me | solution 1 for GlobalTheory.TraceLattice.IsSeries.mem_sh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:52:02.177488+00:00
-- url     : https://prove2.me/submissions/d6e45f4c-ba54-4674-8bad-a6ebc59fbd5e

import Mathlib
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_a3.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelActionShortThetaSeriesRootOfUnityMul
import Definitions.hex_9d.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelCoverDatumSimilitudeAdjointTransport
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EqOfForallAlgClosed
import Definitions.hex_2c.hex_91.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DetCharacterReductionInvariant
import Definitions.hex_92.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ChartIndependenceUnconditional
import Definitions.hex_29.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwistTrivialOnRational

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TraceLattice
open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.FormTies GlobalTheory.OnTies GlobalTheory.ShortMove
open scoped TensorProduct
variable {D : D7}
variable {j : ℕ} {w : WeightFamilies.Wt D j}
namespace GlobalTheory.TraceLattice
namespace IsSeries
theorem _root_.solution {T : Top D} {Λ N P x f} (hG : GoodDatum T j w Λ N P) (hf : IsSeries T j w Λ N P x f) :
    f ∈ T.sh j w :=
  ⟨hf.2.1, Λ, N, x, P, hG.1, hG.2.1, hG.2.2.1, hG.2.2.2.1, hf.1, hG.2.2.2.2, hf.2.2⟩
end IsSeries
end GlobalTheory.TraceLattice
