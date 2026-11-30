-- Prove2me | Theorems.hex_2f.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_smul_mk_f8b5b4651af7
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_smul_mk_f8b5b4651af7
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:06:14.192023+00:00
-- url     : https://prove2.me/theorems/2fa791cd-9ab5-55df-8ca0-f2620f611fe3
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres smul mk f8b5b4651af7: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres smul mk f8b5b4651af7
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres smul mk f8b5b4651af7 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres smul mk f8b5b4651af7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenOnFibres.lean#L206-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenOnFibres.lean#L206-L207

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_smul_mk_f8b5b4651af7 (r x : MRingOver S ι) :
    r • Ideal.Quotient.mk (idealOver y S) x = Ideal.Quotient.mk (idealOver y S) (r * x) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenOnFibres».«smul_mk» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_smul_mk_f8b5b4651af7
