-- Prove2me | Theorems.hex_3d.hex_47.Thm_GroundTheory_Automorphic_Adele2_finiteFourier2_finiteTensor2_mem
-- name    : GroundTheory.Automorphic.Adele2.finiteFourier2_finiteTensor2_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:41:03.640791+00:00
-- url     : https://prove2.me/theorems/3d47e6d0-ec73-58ab-95ee-a5907464557f
-- title:
--   Adele2: finite Fourier2 finite Tensor2 mem
-- statement:
--   The Adele2 construction uses the finite Fourier2 finite Tensor2 mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/ExistsForallAddEqOfMemFiniteSchwartzBruhat2.lean#L234-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/ExistsForallAddEqOfMemFiniteSchwartzBruhat2.lean#L234-L238

import Mathlib
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_36.hex_e7.Def_GroundTheory_AutomorphicForms_GL2_ExistsForallAddEqOfMemFiniteSchwartzBruhat2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Adele2
open GroundTheory.Global NumberField IsDedekindDomain MeasureTheory Measure Filter Topology
open scoped NumberField.AdeleRing Matrix nonZeroDivisors Pointwise
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
variable {K}

theorem GroundTheory.Automorphic.Adele2.finiteFourier2_finiteTensor2_mem {g : Fin 2 → 𝔸ᶠ[K] → ℂ}
    (hg : ∀ i, g i ∈ finiteSchwartzBruhat K) :
    finiteFourier2 K (finiteTensor2 g) ∈ finiteSchwartzBruhat2 K := by sorry
