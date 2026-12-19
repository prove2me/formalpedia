-- Prove2me | solution 1 for CVQKD.Security.publicJointIdealBlocks_actual_marginal
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:19:49.248276+00:00
-- url     : https://prove2.me/submissions/9d0d8a80-84c1-4428-855f-0a1cf49dbb65

import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_44.hex_87.Def_CVQKD_Security_FiniteKeys
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm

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
omit [Fintype F] [DecidableEq Z]

theorem solution (p : F → ℝ) (h : F → Z → K)
    (ρ : Z × Z → HermitianTC E) (f : F) (a b : K) :
    publicJointIdealBlocks p h ρ (f,(a,b)) =
      if a = b then p f • ((Fintype.card K : ℝ)⁻¹ • ∑ zz, ρ zz) else 0 := by
  simp only [publicJointIdealBlocks, correlatedIdeal_apply, pairHash, sum_pushforward]
  split_ifs <;> simp
