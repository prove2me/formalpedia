-- Prove2me | Theorems.hex_20.hex_88.Thm_UpperTheory_pieceT_level_raise_eq_vp
-- name    : UpperTheory.pieceT_level_raise_eq_vp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T17:58:56.130561+00:00
-- url     : https://prove2.me/theorems/20880d46-7f1b-5b38-85eb-7a486cddf0a1
-- title:
--   Upper Theory: piece T level raise eq vp
-- statement:
--   The Upper Theory construction uses the piece T level raise eq vp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/EisensteinModularTowers/PieceTLevelRaiseEqVp.lean#L8-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/EisensteinModularTowers/PieceTLevelRaiseEqVp.lean#L8-L69

import Definitions.hex_b2.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisensteinPieceUnitSetLevelSuccEqStatement
import Definitions.hex_72.hex_da.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_SiegelFixedPoints_IsThBIff
import Definitions.hex_d2.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLamOfLSmulIff
import Definitions.hex_ea.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_EisensteinModularTowers_SmoothedEisensteinCongrOfModEq
import Definitions.hex_1e.hex_69.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_EisensteinModularTowers_PieceTLevelRaiseEqVp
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

theorem UpperTheory.pieceT_level_raise_eq_vp :
    ∀ {K : Type} [Field K] [CharZero K] (l : ℕ) [Fact l.Prime] (N m k : ℕ) (c d : ℤ) (z₀ : ZMod (l ^ m)), 0 < N → ¬ l ∣ N → 1 ≤ m → 3 ≤ k → ¬ (l : ℤ) ∣ c → ¬ (l : ℤ) ∣ d → ∀ (n : ℕ) (ζ : K) (v v' u u' : ℤ × ℤ), IsPrimitiveRoot ζ (N * l ^ (m + n)) → (l : ℤ) ^ n * v.1 ≡ u.1 [ZMOD N] → (l : ℤ) ^ n * v.2 ≡ u.2 [ZMOD N] → (l : ℤ) ^ n * v'.1 ≡ u'.1 [ZMOD N] → (l : ℤ) ^ n * v'.2 ≡ u'.2 [ZMOD N] → ∀ r : ℕ, pieceT N l (m + n) m k (1 : DirichletCharacter K (l ^ m)) c d v v' ζ ((unitSet l (m + n)).filter fun γ : GL (Fin 2) (ZMod (l ^ (m + n))) => (((γ : Matrix (Fin 2) (Fin 2) (ZMod (l ^ (m + n)))).det.val : ℕ) : ZMod (l ^ m)) = z₀) r = vp (l ^ n) (pieceT N l m m k (1 : DirichletCharacter K (l ^ m)) c d u u' (ζ ^ (l ^ n)) ((unitSet l m).filter fun γ : GL (Fin 2) (ZMod (l ^ m)) => (((γ : Matrix (Fin 2) (Fin 2) (ZMod (l ^ m))).det.val : ℕ) : ZMod (l ^ m)) = z₀)) r := by sorry
