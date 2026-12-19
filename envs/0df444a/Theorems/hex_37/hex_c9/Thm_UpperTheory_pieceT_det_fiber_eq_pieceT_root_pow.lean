-- Prove2me | Theorems.hex_37.hex_c9.Thm_UpperTheory_pieceT_det_fiber_eq_pieceT_root_pow
-- name    : UpperTheory.pieceT_det_fiber_eq_pieceT_root_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T17:56:07.010758+00:00
-- url     : https://prove2.me/theorems/37c93887-86fb-533f-a5f0-66a4226d54c9
-- title:
--   Upper Theory: piece T det fiber eq piece T root pow
-- statement:
--   The Upper Theory construction uses the piece T det fiber eq piece T root pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/EisensteinModularTowers/PieceTDetFiberEqPieceTRootPow.lean#L30-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/EisensteinModularTowers/PieceTDetFiberEqPieceTRootPow.lean#L30-L70

import Definitions.hex_72.hex_da.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_SiegelFixedPoints_IsThBIff
import Definitions.hex_d2.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLamOfLSmulIff
import Definitions.hex_ea.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_EisensteinModularTowers_SmoothedEisensteinCongrOfModEq
import Definitions.hex_08.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_EisensteinModularTowers_SmoothedEisensteinRootPow
import Definitions.hex_1a.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_EisensteinModularTowers_PieceTDetFiberEqPieceTRootPow
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4 GlobalTheory.Glue GlobalTheory.KummerEisensteinGalois UpperTheory.Kd.L

theorem UpperTheory.pieceT_det_fiber_eq_pieceT_root_pow :
    ∀ {K : Type} [Field K] [CharZero K] (l : ℕ) [Fact l.Prime] (N m k : ℕ) (c d xt t : ℤ) (ζ : K) (β : ℕ) (z₀ : ZMod (l ^ m)), 0 < N → 1 ≤ m → ζ ^ (N * l ^ m) = 1 → IsUnit z₀ → (β : ZMod (l ^ m)) = z₀ → ∀ r : ℕ, pieceT N l m m k (1 : DirichletCharacter K (l ^ m)) c d (xt, 0) (t, 0) ζ ((unitSet l m).filter fun γ : GL (Fin 2) (ZMod (l ^ m)) => (((γ : Matrix (Fin 2) (Fin 2) (ZMod (l ^ m))).det.val : ℕ) : ZMod (l ^ m)) = z₀) r = pieceT N l m m k (1 : DirichletCharacter K (l ^ m)) c d (xt, 0) (t, 0) (ζ ^ β) ((unitSet l m).filter fun γ => (γ : Matrix (Fin 2) (Fin 2) (ZMod (l ^ m))).det = 1) r := by sorry
