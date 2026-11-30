-- Prove2me | Theorems.hex_0c.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_generatedV_idealOver_5520856d0059
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_generatedV_idealOver_5520856d0059
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:21:20.043838+00:00
-- url     : https://prove2.me/theorems/0caabec0-c920-59cf-9da1-e2df3bbfef51
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres generated V ideal Over 5520856d0059: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres generated V ideal Over 5520856d00
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres generated V ideal Over 5520856d0059 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres generated V ideal Over 5520856d0059 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenOnFibres.lean#L550-L577
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenOnFibres.lean#L550-L577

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
variable (S)

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_generatedV_idealOver_5520856d0059 {a : K → ℤ} {n : ℕ} {w : Fin n → Ω} (hw : ∀ j, w j ∈ chartLat y a 1)
    (hg : KH.GeneratesOn y a w) : KH.GeneratedV S (idealOver y S) a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenOnFibres».«generatedV_idealOver» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_generatedV_idealOver_5520856d0059
