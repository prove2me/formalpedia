-- Prove2me | Theorems.hex_37.hex_f4.Thm_GroundTheory_Automorphic_GJMatrix_finiteFourierPi_mem
-- name    : GroundTheory.Automorphic.GJMatrix.finiteFourierPi_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:21:43.321058+00:00
-- url     : https://prove2.me/theorems/37f4309e-36d7-4edd-9478-ee57347b45bb
-- title:
--   GJMatrix: finite Fourier Pi mem
-- statement:
--   The GJMatrix construction uses the finite Fourier Pi mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixFinite.lean#L262-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixFinite.lean#L262-L279

import Mathlib
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_d1.hex_1e.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
open GroundTheory.Global NumberField IsDedekindDomain MeasureTheory Measure Filter Topology
open scoped NumberField.AdeleRing nonZeroDivisors Pointwise
noncomputable section
variable (K : Type*) [Field K] [NumberField K] {ι : Type*} [Fintype ι]
variable {K}

theorem GroundTheory.Automorphic.GJMatrix.finiteFourierPi_mem {f : (ι → 𝔸ᶠ[K]) → ℂ} (hf : f ∈ finiteSchwartzBruhatPi K) :
    finiteFourierPi K f ∈ finiteSchwartzBruhatPi K := by sorry
