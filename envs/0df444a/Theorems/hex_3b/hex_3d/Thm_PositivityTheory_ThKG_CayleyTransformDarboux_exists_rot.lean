-- Prove2me | Theorems.hex_3b.hex_3d.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_exists_rot
-- name    : PositivityTheory.ThKG.CayleyTransformDarboux.exists_rot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:26:57.70252+00:00
-- url     : https://prove2.me/theorems/3b3dfdc6-1908-5801-b124-ca0a9bebce13
-- title:
--   Cayley Transform Darboux: exists rot
-- statement:
--   The Cayley Transform Darboux construction uses the exists rot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/DarbouxExt.lean#L184-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/DarbouxExt.lean#L184-L211

import Definitions.hex_57.hex_60.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedDeterminedBySpherical
import Definitions.hex_54.hex_31.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_ExistsTorus
import Definitions.hex_b2.hex_20.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EqZeroOfTheta
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_14.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryDoubledBlockDiagOne
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_11.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicSchwartzNeZeroAtOrigin
import Definitions.hex_b6.hex_47.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_DarbouxExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK Matrix
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.CayleyTransformDarboux
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open Polynomial

theorem PositivityTheory.ThKG.CayleyTransformDarboux.exists_rot {ι : Type} [Fintype ι] {n : ℕ} (G : ι → Matrix (Fin n) (Fin n) ℂ) :
    ∃ z : ℂ, z * star z = 1 ∧ star z + 1 ≠ 0 ∧ ∀ w, (z • G w + 1).det ≠ 0 := by sorry
