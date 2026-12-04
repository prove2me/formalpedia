-- Prove2me | Theorems.hex_2b.hex_03.Thm_GlobalTheory_CompanionTheory_EpConvB_sep_adele
-- name    : GlobalTheory.CompanionTheory.EpConvB.sep_adele
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:43:39.670485+00:00
-- url     : https://prove2.me/theorems/2b037058-651c-5470-85ea-c9b3880772eb
-- title:
--   Ep Conv B: sep adele
-- statement:
--   The Ep Conv B construction uses the sep adele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OneAddInvPowMulRpowLe.lean#L261-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OneAddInvPowMulRpowLe.lean#L261-L292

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

theorem GlobalTheory.CompanionTheory.EpConvB.sep_adele {L : (FractionalIdeal (𝓞 K)⁰ K)ˣ} {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ τ : IdeleGroup K, (τ : 𝔸[K]).2 ∈ idealFiniteAdeles L → finiteModule τ ≤ c)
    (t : IdeleGroup K) {a a' : K} (ha : ((t : 𝔸[K]) * algebraMap K 𝔸[K] a).2 ∈ idealFiniteAdeles L)
    (ha' : ((t : 𝔸[K]) * algebraMap K 𝔸[K] a').2 ∈ idealFiniteAdeles L) (hne : a ≠ a') :
    (ideleModule K t : ℝ) / c ≤
      ‖homeomorphMixedSpace K ((t : 𝔸[K]) * algebraMap K 𝔸[K] a).1 -
        homeomorphMixedSpace K ((t : 𝔸[K]) * algebraMap K 𝔸[K] a').1‖ ^ Module.finrank ℚ K := by sorry
