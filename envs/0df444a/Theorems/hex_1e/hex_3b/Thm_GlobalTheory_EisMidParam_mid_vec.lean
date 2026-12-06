-- Prove2me | Theorems.hex_1e.hex_3b.Thm_GlobalTheory_EisMidParam_mid_vec
-- name    : GlobalTheory.EisMidParam.mid_vec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:13:27.528787+00:00
-- url     : https://prove2.me/theorems/1e3b8ffd-29d0-5958-a0d8-7e632e528e36
-- title:
--   Eis Mid Param: mid vec
-- statement:
--   The Eis Mid Param construction uses the mid vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinLineRepsExist.lean#L152-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinLineRepsExist.lean#L152-L197

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_da.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinLineRepsExist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open Formalism.UG (cT)
noncomputable section
open GlobalTheory GlobalTheory.EisMidParam
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.EisMidParam.mid_vec (hσ : ∀ x, σ (σ x) = x) {r : ℕ} {X Y : Matrix (Fin n) (Fin (r + 1)) E}
    (hW : IsWittFrame σ J X Y) (t : ratPts σ J) (hs : ¬ GlobalTheory.EisCT.StabL σ J (col0 X) t.1)
    (ho : GlobalTheory.EisCT.OrthL σ J (col0 X) t.1) :
    ∃ z : Fin n → E, (matHom _ σ J t.1⁻¹).1 *ᵥ GlobalTheory.EisMidHt.adVec F (GlobalTheory.EisMidHt.firstColumn X) =
      GlobalTheory.EisMidHt.adVec F z ∧ hE σ J z z = 0 ∧ hE σ J (GlobalTheory.EisMidHt.firstColumn X) z = 0 ∧
      ∀ l : E, z ≠ l • GlobalTheory.EisMidHt.firstColumn X := by sorry
