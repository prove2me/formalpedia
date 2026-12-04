-- Prove2me | Theorems.hex_3f.hex_e8.Thm_GlobalTheory_CompanionTheory_EpConvB_majorant_tensor
-- name    : GlobalTheory.CompanionTheory.EpConvB.majorant_tensor
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:43:24.694224+00:00
-- url     : https://prove2.me/theorems/3fe8bd76-758b-5a2b-af8b-3f8d161eaad8
-- title:
--   Ep Conv B: majorant tensor
-- statement:
--   The Ep Conv B construction uses the majorant tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OneAddInvPowMulRpowLe.lean#L104-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OneAddInvPowMulRpowLe.lean#L104-L199

import Mathlib
import Definitions.hex_86.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_IsEpCont
import Definitions.hex_02.hex_0e.Def_GroundTheory_GlobalFields_TateThesis_TateMain
import Definitions.hex_db.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousAdeleWeight
import Definitions.hex_05.hex_8e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtra
import Definitions.hex_bb.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneAddInvPowMulRpowLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EpConvB
open NumberField NumberField.mixedEmbedding IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical nonZeroDivisors Pointwise
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Global.IdeleGroup PositivityTheory.RgEis
set_option synthInstance.maxSize 1000
noncomputable section
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.EpConvB.majorant_tensor (φ : 𝓢(ι → mixedSpace K, ℂ)) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (b : ι → 𝔸ᶠ[K]) {C : Set (GL ι 𝔸[K])} (hC : IsCompact C) (A : ℕ) :
    ∃ (M : ℝ) (L : (FractionalIdeal (𝓞 K)⁰ K)ˣ), 0 ≤ M ∧ ∀ m ∈ C, ∀ y : ι → 𝔸[K],
      ‖GJMatrix.schwartzBruhatTensorPi φ (GJMatrix.finiteTensor fun i ↦ cosetIndicator I (b i))
        ((m : Matrix ι ι 𝔸[K]) *ᵥ y)‖ ≤ M * ∏ i, adeleWeight L A (y i) := by sorry
