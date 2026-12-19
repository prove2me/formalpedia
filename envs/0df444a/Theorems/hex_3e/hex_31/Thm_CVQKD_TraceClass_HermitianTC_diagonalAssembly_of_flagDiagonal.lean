-- Prove2me | Theorems.hex_3e.hex_31.Thm_CVQKD_TraceClass_HermitianTC_diagonalAssembly_of_flagDiagonal
-- name    : CVQKD.TraceClass.HermitianTC.diagonalAssembly_of_flagDiagonal
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:55.326959+00:00
-- url     : https://prove2.me/theorems/3e31c2a8-d869-5859-94ee-28dd5d23cca6
-- title:
--   diagonal Assembly of flag Diagonal (TraceClass.TraceNormBlocks)
-- statement:
--   In the `CVQKD.TraceClass.TraceNormBlocks` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.TraceClass.HermitianTC.diagonalAssembly_of_flagDiagonal`) establishes the formalized property **diagonal Assembly of flag Diagonal** within the formalized continuous-variable quantum key distribution infrastructure framework.
--
--   Module context: Actual trace norm of finite classical flag blocks, with arbitrary Hilbert entries. All sums are finite and no completeness in operator norm is asserted.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 8 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.TraceClass.HermitianTC.diagonalAssembly_of_flagDiagonal` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.TraceClass.HermitianTC.diagonalAssembly_of_flagDiagonal (T : HermitianTC (Blocks J E)) (hT : FlagDiagonal (toTC T)) : diagonalAssembly (fun j => diagonalBlock j T) = T`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/TraceClass/TraceNormBlocks.lean#L133-L144

import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_f8.hex_06.Def_CVQKD_TraceClass_OutputAction
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_73.hex_75.Def_CVQKD_TraceClass_TraceNormBlocks_GaussExt
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap

noncomputable section
/-! Actual trace norm of finite classical flag blocks, with arbitrary Hilbert
entries. All sums are finite and no completeness in operator norm is asserted. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical
open CVQKD
open CVQKD.TraceClass
open CVQKD.TraceClass.HermitianTC
open CVQKD.Operator ContinuousLinearMap
variable {J E : Type*} [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem CVQKD.TraceClass.HermitianTC.diagonalAssembly_of_flagDiagonal (T : HermitianTC (Blocks J E))
    (hT : FlagDiagonal (toTC T)) : diagonalAssembly (fun j => diagonalBlock j T) = T := by sorry
