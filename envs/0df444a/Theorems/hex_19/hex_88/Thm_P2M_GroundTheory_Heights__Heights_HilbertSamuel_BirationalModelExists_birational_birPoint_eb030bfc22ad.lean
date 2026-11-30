-- Prove2me | Theorems.hex_19.hex_88.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_birational_birPoint_eb030bfc22ad
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_birational_birPoint_eb030bfc22ad
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:16:40.451133+00:00
-- url     : https://prove2.me/theorems/1988ff71-a589-5277-9420-bfb4e8336f49
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Birational Model Exists birational bir Point eb030bfc22ad: P2 M Ground Theory Heights  Heights Hilbert Samuel Birational Model Exists birational bir
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Birational Model Exists birational bir Point eb030bfc22ad construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Birational Model Exists birational bir Point eb030bfc22ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBirationalModelExists.lean#L174-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBirationalModelExists.lean#L174-L185

import Mathlib
import Definitions.hex_5d.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBirationalModelExists
import Definitions.hex_10.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsMultiHomogX
import Definitions.hex_72.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBirationalModelExists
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
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.BirationalModelExists
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable (P : Ideal (MRing ι)) [P.IsPrime]
variable {P}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_birational_birPoint_eb030bfc22ad (c : ∀ k, ι k) (hc : ∀ k, (X ⟨k, c k⟩ : MRing ι) ∉ P) :
    Birational (birPoint c hc) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BirationalModelExists».«birational_birPoint» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_birational_birPoint_eb030bfc22ad
