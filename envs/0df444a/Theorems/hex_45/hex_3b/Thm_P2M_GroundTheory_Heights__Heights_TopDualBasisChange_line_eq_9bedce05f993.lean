-- Prove2me | Theorems.hex_45.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_TopDualBasisChange_line_eq_9bedce05f993
-- name    : P2M_GroundTheory_Heights__Heights_TopDualBasisChange_line_eq_9bedce05f993
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:41:08.887256+00:00
-- url     : https://prove2.me/theorems/453bcd29-8da2-5f38-9205-80e586ee4836
-- title:
--   P2 M Ground Theory Heights  Heights Top Dual Basis Change line eq 9bedce05f993: P2 M Ground Theory Heights  Heights Top Dual Basis Change line eq 9bedce05f993
-- statement:
--   The P2 M Ground Theory Heights  Heights Top Dual Basis Change line eq 9bedce05f993 construction uses the P2 M Ground Theory Heights  Heights Top Dual Basis Change line eq 9bedce05f993 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualTopBasisChange.lean#L146-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualTopBasisChange.lean#L146-L156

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
omit [DecidableEq T₂]

theorem P2M_GroundTheory_Heights__Heights_TopDualBasisChange_line_eq_9bedce05f993 {A : Matrix T T₂ ℤ} {b : Module.Basis T ℤ (dualLattice F)}
    (hb : Function.Bijective (Matrix.mulVecLin (dualEmbMatrix b)))
    {b₂ : Module.Basis T₂ ℤ (dualLattice F)}
    (hb₂ : Function.Bijective (Matrix.mulVecLin (dualEmbMatrix b₂)))
    (hA : ∀ s j, (b₂ s : Fin i → K) j = ∑ t, (A t s : K) * (b t : Fin i → K) j)
    (hAB : ∃ B : Matrix T₂ T ℤ, A * B = 1) :
    intCoordLine A hAB (dualLine F b₂ hb₂) = dualLine F b hb := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TopDualBasisChange».«line_eq» := P2M_GroundTheory_Heights__Heights_TopDualBasisChange_line_eq_9bedce05f993
