-- Prove2me | Theorems.hex_31.hex_b0.Thm_GlobalTheory_GxConj_sub_mul_right
-- name    : GlobalTheory.GxConj.sub_mul_right
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:02:08.57949+00:00
-- url     : https://prove2.me/theorems/31b08bf4-0eff-587a-b690-4fd852094c95
-- title:
--   Gx Conj: sub mul right
-- statement:
--   The Gx Conj construction uses the sub mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GxDoubleCoset.lean#L38-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GxDoubleCoset.lean#L38-L53

import Mathlib
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
import Definitions.hex_2c.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_WeightConstA
import Definitions.hex_b6.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GxDoubleCoset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ComplexConjugate ENNReal
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
noncomputable section
open GlobalTheory GlobalTheory.GxConj
variable {r n : ℕ}

theorem GlobalTheory.GxConj.sub_mul_right {l : ℕ} {ι : Type*} (hl : l ≤ r + 1) (A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (B : Matrix ι (Fin (r + 1)) ℂ) (c : Fin l → ι) (hA : ∀ a b, a < b → A a b = 0) :
    (B * Aᵀ).submatrix c (Fin.castLE hl) =
      B.submatrix c (Fin.castLE hl) * (A.submatrix (Fin.castLE hl) (Fin.castLE hl))ᵀ := by sorry
