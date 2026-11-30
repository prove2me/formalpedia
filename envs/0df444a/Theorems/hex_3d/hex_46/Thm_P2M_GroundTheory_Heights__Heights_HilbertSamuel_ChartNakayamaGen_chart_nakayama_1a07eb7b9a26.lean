-- Prove2me | Theorems.hex_3d.hex_46.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_chart_nakayama_1a07eb7b9a26
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_chart_nakayama_1a07eb7b9a26
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:22:25.912017+00:00
-- url     : https://prove2.me/theorems/3d46f9de-152a-55a5-92f9-8395095d6bea
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen chart nakayama 1a07eb7b9a26: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen chart nakayama 1a07eb7b9a26
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen chart nakayama 1a07eb7b9a26 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen chart nakayama 1a07eb7b9a26 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartNakayamaGenLocal.lean#L153-L344
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartNakayamaGenLocal.lean#L153-L344

import Mathlib
import Definitions.hex_d6.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenNear
import Definitions.hex_27.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartNakayamaGenAgree
import Definitions.hex_1e.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartNakayamaGenLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChartNakayamaGen
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_chart_nakayama_1a07eb7b9a26 {M : Type} [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M]
    [IsScalarTower S (MRingOver S ι) M] {𝓜 : (K → ℤ) → Submodule S M} {P : Ideal (MRingOver S ι)} {d : K → ℤ}
    (hS : IsNoetherianRing S) (hM : Module.Finite (MRingOver S ι) M) (h𝓜 : KH.IsMGraded S ι 𝓜)
    (hP : P.IsPrime) (c : ∀ k, ι k) (hc : ∀ k, (X ⟨k, c k⟩ : MRingOver S ι) ∉ P)
    (hgen : ∀ x ∈ KH.locPart ι 𝓜 (KH.cellMon S (chart c).1) d, ∃ z ∈ KH.cechZc ι 𝓜 d 0,
      x - z (chart c) ∈ locIdealPart 𝓜 (KH.cellMon S (chart c).1) P d) :
    ∃ (f₀ : MRingOver S ι) (δ₀ : K → ℕ), IsMultiHomog f₀ δ₀ ∧ f₀ ∉ P ∧
      ∀ x ∈ KH.locPart ι 𝓜 (KH.cellMon S (chart c).1) d, ∃ (t : MRingOver S ι) (a : K → ℕ) (r : ℕ)
        (p : Fin r → MRingOver S ι) (z : Fin r → KH.CechC S ι M 0),
        t ∈ KH.cellMon S (chart c).1 ∧ IsMultiHomog t a ∧ (∀ j, IsMultiHomog (p j) (a + δ₀)) ∧
        (∀ j, z j ∈ KH.cechZc ι 𝓜 d 0) ∧ (f₀ * t) • x = ∑ j, p j • z j (chart c) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartNakayamaGen».«chart_nakayama» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_chart_nakayama_1a07eb7b9a26
