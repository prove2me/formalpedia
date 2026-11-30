-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBH.glue_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:17:09.431252+00:00
-- url     : https://prove2.me/submissions/a9ab049c-4876-4c63-9fe2-44db7b2f3101

import Definitions.hex_fd.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurableEmbeddingLevM
import Definitions.hex_33.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockRelationTwistedHeight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff ENNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
  {z z' : Fin (2 * ρ + k + 1) → ℂ} {π : Mx k (1 + ρ) → (Wp →L[ℂ] Wp)} {π' : Mx k (1 + ρ) → (Wq →L[ℂ] Wq)}
  {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.PBH
theorem _root_.solution (c c' : Fin ρ → ℂ) (c'' : P5.Cf ρ 0) : P5.glue 0 c c'' = P5.glue 0 c' c'' := by
  funext l
  unfold P5.glue
  have h : ((0 : Fin (ρ + 1)) : ℕ) ≤ l.val := Nat.zero_le _
  rw [dif_pos h, dif_pos h]
end Formalism.FourierDecayAlt.P.PBH
