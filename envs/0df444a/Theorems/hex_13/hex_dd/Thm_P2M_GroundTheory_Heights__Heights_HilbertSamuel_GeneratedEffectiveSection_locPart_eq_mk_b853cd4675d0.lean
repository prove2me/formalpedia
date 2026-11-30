-- Prove2me | Theorems.hex_13.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedEffectiveSection_locPart_eq_mk_b853cd4675d0
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedEffectiveSection_locPart_eq_mk_b853cd4675d0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:26:00.297323+00:00
-- url     : https://prove2.me/theorems/13ddd4db-578a-4f07-b720-cf317127c59f
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Effective Section loc Part eq mk b853cd4675d0: P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Effective Section loc Part eq m
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Effective Section loc Part eq mk b853cd4675d0 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Effective Section loc Part eq mk b853cd4675d0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedEffectiveSection.lean#L67-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedEffectiveSection.lean#L67-L101

import Mathlib
import Definitions.hex_71.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedEffectiveSection
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_0c.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVocabDivCycle
import Definitions.hex_96.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_DivCycleEqZeroOfFormNotMem
import Definitions.hex_48.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Cartier
import Definitions.hex_d9.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGeneratedEffectiveSection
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedEffectiveSection
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {V : Ideal (MRingOver F ι)}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedEffectiveSection_locPart_eq_mk_b853cd4675d0 {T : Submonoid (MRingOver F ι)} {c : K → ℤ}
    {x : LocalizedModule T (MRingOver F ι ⧸ V)} (hx : x ∈ KH.locPart ι (KH.quotPart F V) T c) :
    ∃ (m : MRingOver F ι ⧸ V) (t : T) (β : K → ℕ), IsMultiHomog (t : MRingOver F ι) β ∧
      m ∈ KH.quotPart F V (c + fun k => (β k : ℤ)) ∧ x = LocalizedModule.mk m t := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GeneratedEffectiveSection».«locPart_eq_mk» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedEffectiveSection_locPart_eq_mk_b853cd4675d0
