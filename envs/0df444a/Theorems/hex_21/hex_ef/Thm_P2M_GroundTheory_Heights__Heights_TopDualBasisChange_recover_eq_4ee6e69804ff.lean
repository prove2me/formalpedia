-- Prove2me | Theorems.hex_21.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_TopDualBasisChange_recover_eq_4ee6e69804ff
-- name    : P2M_GroundTheory_Heights__Heights_TopDualBasisChange_recover_eq_4ee6e69804ff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:41:10.681452+00:00
-- url     : https://prove2.me/theorems/21efdf7a-ef97-59e4-b1a2-97fa171c6fc6
-- title:
--   P2 M Ground Theory Heights  Heights Top Dual Basis Change recover eq 4ee6e69804ff: P2 M Ground Theory Heights  Heights Top Dual Basis Change recover eq 4ee6e69804ff
-- statement:
--   The P2 M Ground Theory Heights  Heights Top Dual Basis Change recover eq 4ee6e69804ff construction uses the P2 M Ground Theory Heights  Heights Top Dual Basis Change recover eq 4ee6e69804ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualTopBasisChange.lean#L120-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualTopBasisChange.lean#L120-L142

import Mathlib
import Definitions.hex_4e.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualTopBasisChange
import Definitions.hex_9a.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordChange
import Definitions.hex_db.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopBasisChange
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
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.TopDualBasisChange
variable {T T₂ : Type} [Fintype T] [DecidableEq T] [Fintype T₂] [DecidableEq T₂]
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {F : HermLattice K i}
omit [DecidableEq T] [Fintype T₂] [DecidableEq T₂]

theorem P2M_GroundTheory_Heights__Heights_TopDualBasisChange_recover_eq_4ee6e69804ff {A : Matrix T T₂ ℤ} {b : Module.Basis T ℤ (dualLattice F)}
    (hb : Function.Bijective (Matrix.mulVecLin (dualEmbMatrix b)))
    {b₂ : Module.Basis T₂ ℤ (dualLattice F)}
    (hb₂ : Function.Bijective (Matrix.mulVecLin (dualEmbMatrix b₂)))
    (hA : ∀ s j, (b₂ s : Fin i → K) j = ∑ t, (A t s : K) * (b t : Fin i → K) j)
    (z : (Σ _ : Unit, T) → ℂ) :
    dualRecover b₂ hb₂ (fun s => intCoordPt A z ⟨(), s⟩) = dualRecover b hb (fun t => z ⟨(), t⟩) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TopDualBasisChange».«recover_eq» := P2M_GroundTheory_Heights__Heights_TopDualBasisChange_recover_eq_4ee6e69804ff
