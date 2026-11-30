-- Prove2me | Theorems.hex_2d.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_LatticeModel_dehom_div_mem_adjoin_bc6b541a5772
-- name    : P2M_GroundTheory_Heights__Heights_LatticeModel_dehom_div_mem_adjoin_bc6b541a5772
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T03:28:46.251838+00:00
-- url     : https://prove2.me/theorems/2d8a55e9-34dc-459a-ac52-ea54e93231b3
-- title:
--   P2 M Ground Theory Heights  Heights Lattice Model dehom div mem adjoin bc6b541a5772: P2 M Ground Theory Heights  Heights Lattice Model dehom div mem adjoin bc6b541a5772
-- statement:
--   The P2 M Ground Theory Heights  Heights Lattice Model dehom div mem adjoin bc6b541a5772 construction uses the P2 M Ground Theory Heights  Heights Lattice Model dehom div mem adjoin bc6b541a5772 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/POneBlockModel.lean#L41-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/POneBlockModel.lean#L41-L59

import Mathlib
import Definitions.hex_d3.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_POneBlockModelB
import Definitions.hex_03.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsGrassHeight
import Definitions.hex_e9.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_POneBlockModel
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
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.LatticeModel
variable {K : Type} [Field K] [NumberField K] {N r : ℕ} {L : Submodule (𝓞 K) (Fin (r + 1) → K)}
  {φ : Fin (N + 1) → Fin (r + 1) → K}

theorem P2M_GroundTheory_Heights__Heights_LatticeModel_dehom_div_mem_adjoin_bc6b541a5772 (hL : L.FG) (hφ : IsDualBasis L φ) (u : Fin (r + 1) → K) :
    dehom K r (latticeForm u) / latticeCoord φ ⟨(), 0⟩ ∈
      IntermediateField.adjoin ℚ (coneRatios (latticeCoord φ) fun _ : Unit ↦ (0 : Fin (N + 1))) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LatticeModel».«dehom_div_mem_adjoin» := P2M_GroundTheory_Heights__Heights_LatticeModel_dehom_div_mem_adjoin_bc6b541a5772
