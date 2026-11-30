-- Prove2me | Theorems.hex_40.hex_aa.Thm_GroundTheory_Automorphic_GL2Classical_eq_of_inv_mul_mem_Gamma0Level
-- name    : GroundTheory.Automorphic.GL2Classical.eq_of_inv_mul_mem_Gamma0Level
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:43:41.249564+00:00
-- url     : https://prove2.me/theorems/40aa170c-d1e6-568e-be65-cc9c6d6c6744
-- title:
--   GL2 Classical: eq of inv mul mem Gamma0 Level
-- statement:
--   The GL2 Classical construction uses the eq of inv mul mem Gamma0 Level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/HeckeCosets.lean#L351-L393
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/HeckeCosets.lean#L351-L393

import Mathlib
import Definitions.hex_1b.hex_13.Def_GroundTheory_AutomorphicForms_GL2Classical_Adelic
import Definitions.hex_c1.hex_d4.Def_GroundTheory_AutomorphicForms_GL2Classical_ConstantTerm
import Definitions.hex_44.hex_9d.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open GroundTheory.Global
open scoped Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable (N : ℕ) [NeZero N]
variable (p : ℕ) [NeZero p]
variable [Fact p.Prime]

theorem GroundTheory.Automorphic.GL2Classical.eq_of_inv_mul_mem_Gamma0Level {ξ ξ' : GL (Fin 2) ℚ} (hξ : ξ ∈ heckeReps N p)
    (hξ' : ξ' ∈ heckeReps N p)
    (h : (finiteDiagonal ℚ 2 ξ)⁻¹ * finiteDiagonal ℚ 2 ξ' ∈ Gamma0Level N) : ξ = ξ' := by sorry
