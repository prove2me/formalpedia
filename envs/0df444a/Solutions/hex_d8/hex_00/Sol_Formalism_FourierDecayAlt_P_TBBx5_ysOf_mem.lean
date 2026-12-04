-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TBBx5.ysOf_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:06:23.616521+00:00
-- url     : https://prove2.me/submissions/e1db8751-914a-44b3-951d-e0d4f01258f5

import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_81.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftDegreeLemmas
import Definitions.hex_a3.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SizeAtMinusW
import Definitions.hex_d9.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AeNeZeroComplex
import Definitions.hex_54.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairingTriangular
import Definitions.hex_bc.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OnePointBasisFundamentalDomainVolume

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TBBx5
open Formalism.FourierDecayAlt Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal ComplexOrder
noncomputable section
open Classical
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.TBBx5
theorem _root_.solution {K d : ℕ} {Y : Finset ℝ} (grid : Fin K → Fin (d + 1) → ℝ) (hY : ∀ a i, grid a i ∈ Y)
    (n : Fin K → Fin (d + 1)) : ∀ y ∈ ysOf grid n, y ∈ Y := by
  intro y hy
  obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hy
  exact hY a (n a)
end Formalism.FourierDecayAlt.P.TBBx5
