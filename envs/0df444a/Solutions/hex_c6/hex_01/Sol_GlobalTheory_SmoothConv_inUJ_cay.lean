-- Prove2me | solution 1 for GlobalTheory.SmoothConv.inUJ_cay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:34:33.268249+00:00
-- url     : https://prove2.me/submissions/4bdc96cd-aee9-4d3c-a26d-5d49273969eb

import Mathlib
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_47.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContDiffExtensionOfIsClosed
import Definitions.hex_17.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothContinuousConvolutionRealPointsUnitary
import Theorems.hex_32.hex_92.Thm_GlobalTheory_SmoothConv_adj_mul
import Theorems.hex_34.hex_26.Thm_GlobalTheory_SmoothConv_adj_one
import Theorems.hex_f2.hex_e7.Thm_GlobalTheory_SmoothConv_adj_add
import Theorems.hex_77.hex_c2.Thm_GlobalTheory_SmoothConv_adj_sub
import Theorems.hex_6a.hex_a6.Thm_GlobalTheory_SmoothConv_inUJ_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.SmoothConv
variable {n : ℕ} (ε : Fin n → Bool)
namespace GlobalTheory.SmoothConv
theorem _root_.solution {X : Matrix (Fin n) (Fin n) ℂ} (hX : adj ε X = -X) (h : (1 + X).det ≠ 0) :
    inUJ ε (cay X) := by
  have h1 : (1 + X) * (1 + X)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (Ne.isUnit h)
  rw [inUJ_iff, cay]
  generalize (1 + X)⁻¹ = W at h1
  have h2 := congrArg (adj ε) h1
  rw [adj_mul, adj_add, adj_one, hX] at h2
  rw [adj_mul, adj_sub, adj_one, hX]
  calc _ = adj ε W * (1 + -X) * ((1 + X) * W) := by noncomm_ring
    _ = 1 := by rw [h1, h2, mul_one]
end GlobalTheory.SmoothConv
