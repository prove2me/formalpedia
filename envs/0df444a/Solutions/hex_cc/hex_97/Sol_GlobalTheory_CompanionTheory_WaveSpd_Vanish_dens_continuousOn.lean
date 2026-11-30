-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveSpd.Vanish.dens_continuousOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:29:02.839425+00:00
-- url     : https://prove2.me/submissions/0728fd91-9036-49d3-bf0a-1c0a65c65a6f

import Mathlib
import Definitions.hex_bd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Rr
import Definitions.hex_c7.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfDerivLeMul
import Definitions.hex_b9.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothTimeRightDerivativesCommute
import Definitions.hex_68.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnergyEstimateOfLengthFunctionStatement
import Definitions.hex_6f.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnergyIdentityOfLengthFunction
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_7f.hex_72.Thm_GlobalTheory_CompanionTheory_WaveSpd_Sm_add
import Theorems.hex_13.hex_bf.Thm_GlobalTheory_CompanionTheory_WaveSpd_sm_calculus


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveSpd
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveSpd GlobalTheory.CompanionTheory.WaveSpd.Vanish
variable {n : ℕ} {W : Type} [NormedAddCommGroup W]
namespace GlobalTheory.CompanionTheory.WaveSpd.Vanish
theorem _root_.solution [NormedSpace ℝ W] (u : ℝ → Mat n → W) (hu : Sm u) (s : ℝ) :
    ContinuousOn (dens u s) (GLs n) := by
  obtain ⟨h1, h2, h3, -, -⟩ := GlobalTheory.CompanionTheory.WaveSpd.sm_calculus u hu
  have a : ContinuousOn (dt u s) (GLs n) := ((GlobalTheory.CompanionTheory.WaveSpd.sm_calculus (dt u) h1).2.2.1 s).continuousOn
  have b : ContinuousOn (u s) (GLs n) := (h3 s).continuousOn
  have c : ∀ p : Ix n, ContinuousOn (Rt (hm p) u s) (GLs n) := fun p =>
    ((GlobalTheory.CompanionTheory.WaveSpd.sm_calculus (Rt (hm p) u) (h2 (hm p))).2.2.1 s).continuousOn
  unfold dens
  refine ((a.norm.pow 2).add (continuousOn_const.mul ?_)).add (b.norm.pow 2)
  exact continuousOn_finsetSum _ (fun p _ => (c p).norm.pow 2)
end GlobalTheory.CompanionTheory.WaveSpd.Vanish
