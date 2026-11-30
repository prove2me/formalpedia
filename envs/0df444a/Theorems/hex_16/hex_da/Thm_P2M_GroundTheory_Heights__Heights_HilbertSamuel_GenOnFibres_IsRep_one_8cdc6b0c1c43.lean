-- Prove2me | Theorems.hex_16.hex_da.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_one_8cdc6b0c1c43
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_one_8cdc6b0c1c43
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:07:38.315205+00:00
-- url     : https://prove2.me/theorems/16da72d7-1da0-40e7-89d2-ba1bcbde27d3
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres Is Rep one 8cdc6b0c1c43: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres Is Rep one 8cdc6b0c1c43
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres Is Rep one 8cdc6b0c1c43 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres Is Rep one 8cdc6b0c1c43 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenOnFibres.lean#L301-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenOnFibres.lean#L301-L311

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
variable {Ω : Type} [Field Ω] (y : (Σ k, ι k) → Ω) (S : Type) [CommRing S]
variable {y S}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_one_8cdc6b0c1c43 {T : Submonoid (MRingOver S ι)} {c : ∀ k, ι k} :
    IsRep y S T (1 : LocalizedModule T (MRingOver S ι ⧸ idealOver y S)) c 1 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenOnFibres».«IsRep».«one» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_one_8cdc6b0c1c43
