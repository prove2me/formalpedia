-- Prove2me | Theorems.hex_43.hex_b0.Thm_GroundTheory_Automorphic_GJGlobal_exists_isCompact_finMat_siegelSet
-- name    : GroundTheory.Automorphic.GJGlobal.exists_isCompact_finMat_siegelSet
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:19:17.642477+00:00
-- url     : https://prove2.me/theorems/43b0ca76-59e4-53ca-bf1e-aa1bb01a7537
-- title:
--   GJGlobal: exists is Compact fin Mat siegel Set
-- statement:
--   The GJGlobal construction uses the exists is Compact fin Mat siegel Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLatticeBounds.lean#L83-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLatticeBounds.lean#L83-L106

import Mathlib
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice
import Definitions.hex_5a.hex_3a.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLatticeBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Topology Filter Set
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open GroundTheory.Global GJMatrix
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.GJGlobal.exists_isCompact_finMat_siegelSet {ω : Set (AdelicGLn.AdelicGL K n)} (hω : IsCompact ω)
    (t : ℝ) : ∃ Q : Set (Matrix (Fin n) (Fin n) 𝔸ᶠ[K]), IsCompact Q ∧
      ∀ x ∈ Reduction.siegelSet n ω t, finMat (x : Matrix (Fin n) (Fin n) 𝔸[K]) ∈ Q ∧
        finMat ((x⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) ∈ Q := by sorry
