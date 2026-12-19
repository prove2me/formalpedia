-- Prove2me | Theorems.hex_3a.hex_04.Thm_CVQKD_Security_assembly_smul
-- name    : CVQKD.Security.assembly_smul
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:09.276431+00:00
-- url     : https://prove2.me/theorems/3a048b7c-ec61-5470-9648-af859e7d82db
-- title:
--   assembly smul (Security.ClassicalProducts)
-- statement:
--   In the `CVQKD.Security.ClassicalProducts` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Security.assembly_smul`) establishes the formalized property **assembly smul** within the formalized continuous-variable quantum key distribution infrastructure framework.
--
--   Module context: Exact regrouping of finite classical transcript blocks. These are norm and operator equalities; no public message is removed or charged a factor.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 4 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Security.assembly_smul` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Security.assembly_smul (a : ℝ) (ρ : C → HermitianTC E) : diagonalAssembly (fun c => a • ρ c) = a • diagonalAssembly ρ`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Security/ClassicalProducts.lean#L18-L21

import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks

noncomputable section
/-! Exact regrouping of finite classical transcript blocks. These are norm
and operator equalities; no public message is removed or charged a factor. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexOrder
open CVQKD
open CVQKD.Security
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Parallel.Extraction
variable {J C Z K F E : Type*} [Fintype J] [Fintype C] [Fintype Z]
  [Fintype K] [Fintype F] [DecidableEq K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem CVQKD.Security.assembly_smul (a : ℝ) (ρ : C → HermitianTC E) :
    diagonalAssembly (fun c => a • ρ c) = a • diagonalAssembly ρ := by sorry
