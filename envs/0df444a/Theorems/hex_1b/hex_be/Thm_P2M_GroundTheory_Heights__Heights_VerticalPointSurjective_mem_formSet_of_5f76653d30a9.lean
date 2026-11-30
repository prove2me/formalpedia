-- Prove2me | Theorems.hex_1b.hex_be.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_mem_formSet_of_5f76653d30a9
-- name    : P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_mem_formSet_of_5f76653d30a9
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:36:43.062567+00:00
-- url     : https://prove2.me/theorems/1bbea841-65b8-54d9-b4da-7af40352d482
-- title:
--   P2 M Ground Theory Heights  Heights Vertical Point Surjective mem form Set of 5f76653d30a9: P2 M Ground Theory Heights  Heights Vertical Point Surjective mem form Set of 5f76653d30a9
-- statement:
--   The P2 M Ground Theory Heights  Heights Vertical Point Surjective mem form Set of 5f76653d30a9 construction uses the P2 M Ground Theory Heights  Heights Vertical Point Surjective mem form Set of 5f76653d30a9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertPointSurj.lean#L95-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertPointSurj.lean#L95-L99

import Mathlib
import Definitions.hex_5f.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsVertPointLengthSteps
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_53.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PVertPointSurj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.VerticalPointSurjective
variable {T : Type} [Fintype T]
variable {K' : Type} [Field K']

theorem P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_mem_formSet_of_5f76653d30a9 {y : (Σ _ : Unit, T) → K'} {t : T} {Q : Ideal (MRing (fun _ : Unit => T))}
    {c : curveRing y} (e : ℕ) {g : MRing (fun _ : Unit => T)} (hg : IsMultiHomog g (fun _ => e))
    (hv : aeval y g = (c : K') * y ⟨(), t⟩ ^ e) (hgQ : g ∈ Q) : c ∈ formSet y t Q := by sorry

alias «GroundTheory».«Heights₂».«Heights».«VerticalPointSurjective».«mem_formSet_of» := P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_mem_formSet_of_5f76653d30a9
