-- Prove2me | Theorems.hex_2d.hex_b5.Thm_GlobalTheory_FlagOverField_par_transpose_fnOf
-- name    : GlobalTheory.FlagOverField.par_transpose_fnOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:00:09.927637+00:00
-- url     : https://prove2.me/theorems/2db5664f-e7c5-5c50-a81a-2dc3865f01cd
-- title:
--   Flag Over Field: par transpose fn Of
-- statement:
--   The Flag Over Field construction uses the par transpose fn Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedFrameParahoricTransition.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedFrameParahoricTransition.lean#L16-L26

import Mathlib
import Definitions.hex_d0.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFramePullbackSections
import Definitions.hex_2b.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFrameParahoricTransition
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_UnipotentInvariant_BiInvariant_transpose
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_0d.hex_b0.Thm_GlobalTheory_ZJ_TestNorm_gen_mem
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.FlagBundle GlobalTheory.ProjVar GlobalTheory.FlagCell GlobalTheory.CovTest GlobalTheory.FlagOverField
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagOverField
open GlobalTheory.Cartier
variable {F : Type} [Field F] {Y : Var F}

theorem GlobalTheory.FlagOverField.par_transpose_fnOf {n : ℕ} {y : Y.X} {W : Y.X.Opens} (hy : y ∈ W)
    (N : Matrix (Fin n) (Fin n) Γ(Y.X, W)) (hN : IsUnit N.det) :
    (∀ i j, RegAt y ((N.map (fnOf W (gen_mem hy))).transpose i j)) ∧
      ((N.map (fnOf W (gen_mem hy))).transpose).det ≠ 0 ∧
      RegAt y ((N.map (fnOf W (gen_mem hy))).transpose).det⁻¹ := by sorry
