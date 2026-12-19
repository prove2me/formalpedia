-- Prove2me | solution 1 for CVQKD.Security.publicJoint_distance_formula
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:20:14.572323+00:00
-- url     : https://prove2.me/submissions/7bdf55bc-e8cb-470d-b3e6-be2f7310c7a7

import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_44.hex_87.Def_CVQKD_Security_FiniteKeys
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks

noncomputable section

/-! Common public hashing of the actual pair of raw strings. Every finite
public record may remain inside the arbitrary retained Hilbert block E. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open CVQKD
open CVQKD.Security
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Parallel.Extraction
variable {Z K F E : Type*} [Fintype Z] [Fintype K] [Fintype F]
  [DecidableEq Z] [DecidableEq K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [DecidableEq Z]

theorem solution (p : F → ℝ) (hp : ProbabilityWeights p)
    (h : F → Z → K) (ρ : Z × Z → HermitianTC E) :
    (1 / 2 : ℝ) * ‖publicJointState p h ρ - publicJointIdeal p h ρ‖ =
      ∑ f, p f * ((1 / 2 : ℝ) * ‖diagonalAssembly (pairHash (h f) ρ) -
        diagonalAssembly (correlatedIdeal (pairHash (h f) ρ))‖) := by
  simp only [publicJointState, publicJointIdeal, ← diagonalAssembly_sub,
    diagonalAssembly_norm, publicJointBlocks, publicJointIdealBlocks,
    ← smul_sub, norm_smul, Real.norm_of_nonneg (hp.1 _), Fintype.sum_prod_type,
    ← Finset.mul_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  ring
