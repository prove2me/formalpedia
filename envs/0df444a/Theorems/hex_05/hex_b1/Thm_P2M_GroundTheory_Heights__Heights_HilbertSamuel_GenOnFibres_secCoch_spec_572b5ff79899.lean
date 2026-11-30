-- Prove2me | Theorems.hex_05.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_secCoch_spec_572b5ff79899
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_secCoch_spec_572b5ff79899
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:06:16.945056+00:00
-- url     : https://prove2.me/theorems/05b1e33a-cdbf-599e-b763-ca9b9e4c334c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres sec Coch spec 572b5ff79899: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres sec Coch spec 572b5ff79899
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres sec Coch spec 572b5ff79899 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres sec Coch spec 572b5ff79899 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenOnFibres.lean#L518-L526
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenOnFibres.lean#L518-L526

import Mathlib
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω} {S : Type} [CommRing S]
variable [LinearOrder K] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_secCoch_spec_572b5ff79899 {s : Ω} {a : K → ℤ} (hs : s ∈ chartLat y a 1) (J : KH.Cell K ι 0)
    (hc : ∀ k, y ⟨k, cellChart J k⟩ ≠ 0) :
    IsRep y S (KH.cellMon S J.1) (secCoch y S s a J) (cellChart J) s a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenOnFibres».«secCoch_spec» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_secCoch_spec_572b5ff79899
