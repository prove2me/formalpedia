-- Prove2me | Theorems.hex_18.hex_40.Thm_GroundTheory_Automorphic_GJMatrix_mixedFourierInvPi_mixedFourierPi
-- name    : GroundTheory.Automorphic.GJMatrix.mixedFourierInvPi_mixedFourierPi
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T00:56:04.859393+00:00
-- url     : https://prove2.me/theorems/184056a4-8c7e-4d3e-b4e2-1d62ed3165d2
-- title:
--   GJMatrix: mixed Fourier Inv Pi mixed Fourier Pi
-- statement:
--   The GJMatrix construction uses the mixed Fourier Inv Pi mixed Fourier Pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixInfinite.lean#L148-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixInfinite.lean#L148-L160

import Mathlib
import Definitions.hex_25.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_TraceLatticePoisson
import Definitions.hex_3f.hex_1a.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixInfinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
open GroundTheory.Global NumberField NumberField.mixedEmbedding MeasureTheory Module Filter
open scoped FourierTransform SchwartzMap RealInnerProductSpace nonZeroDivisors Classical
set_option synthInstance.maxSize 1000
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
variable {ι : Type*} [Fintype ι]

theorem GroundTheory.Automorphic.GJMatrix.mixedFourierInvPi_mixedFourierPi (f : 𝓢(ι → mixedSpace K, ℂ))
    (x : ι → mixedSpace K) : mixedFourierInvPi K (mixedFourierPi K f) x = f x := by sorry
