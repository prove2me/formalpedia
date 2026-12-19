-- Prove2me | Theorems.hex_11.hex_d7.Thm_CVQKD_Parallel_Extraction_exists_whitened_block
-- name    : CVQKD.Parallel.Extraction.exists_whitened_block
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:18.167514+00:00
-- url     : https://prove2.me/theorems/11d75c1c-0ca7-5912-80e0-13b1dd8ddfab
-- title:
--   exists whitened block (Parallel.Extraction.Whitening)
-- statement:
--   In the `CVQKD.Parallel.Extraction.Whitening` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Parallel.Extraction.exists_whitened_block`) establishes the following result: Every dominated block has a PSD whitened representative even when S is singular.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 2 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Parallel.Extraction.exists_whitened_block` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Parallel.Extraction.exists_whitened_block (A S : Matrix I I ℂ) (hA : 0 ≤ A) (hAS : A ≤ S) : ∃ B : HermitianMat I ℂ, 0 ≤ B ∧ B.mat ≤ CFC.sqrt S ∧ fourthRoot S * B.mat * fourthRoot S = A`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Parallel/Extraction/Whitening.lean#L26-L54

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_8e.hex_25.Def_CVQKD_Parallel_Extraction_Whitening

noncomputable section
/-! Finite singularity-safe whitening and the weighted Schatten estimate.
There are no inverses in this construction. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Extraction
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem CVQKD.Parallel.Extraction.exists_whitened_block (A S : Matrix I I ℂ) (hA : 0 ≤ A) (hAS : A ≤ S) :
    ∃ B : HermitianMat I ℂ, 0 ≤ B ∧ B.mat ≤ CFC.sqrt S ∧
      fourthRoot S * B.mat * fourthRoot S = A := by sorry
