-- Prove2me | Theorems.hex_23.hex_df.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_homog_smul_72ac96ff5235
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_homog_smul_72ac96ff5235
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:27:19.81098+00:00
-- url     : https://prove2.me/theorems/23dfd230-4f3f-5b25-9b8f-364e33a025b1
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section homog smul 72ac96ff5235: P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section homog smul 72ac96ff5235
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section homog smul 72ac96ff5235 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section homog smul 72ac96ff5235 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PZeroCocycleSection.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PZeroCocycleSection.lean#L23-L25

import Mathlib
import Definitions.hex_70.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsZeroCocycleSection
import Definitions.hex_93.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZeroCocycleSection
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ZeroCocycleSection
set_option linter.unusedSectionVars false
open GenOnFibres
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {S : Type} [CommRing S] {V : Ideal (MRingOver S ι)}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_homog_smul_72ac96ff5235 {p : MRingOver S ι} {a : K → ℕ} (r : S) (hp : IsMultiHomog p a) :
    IsMultiHomog (r • p) a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ZeroCocycleSection».«homog_smul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_homog_smul_72ac96ff5235
