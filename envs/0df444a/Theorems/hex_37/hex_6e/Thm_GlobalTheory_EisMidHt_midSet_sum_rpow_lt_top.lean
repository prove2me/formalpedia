-- Prove2me | Theorems.hex_37.hex_6e.Thm_GlobalTheory_EisMidHt_midSet_sum_rpow_lt_top
-- name    : GlobalTheory.EisMidHt.midSet_sum_rpow_lt_top
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T07:10:11.069471+00:00
-- url     : https://prove2.me/theorems/376e0bd9-5b89-53a7-ba5e-a27d4e7da22f
-- title:
--   Eis Mid Ht: mid Set sum rpow lt top
-- statement:
--   The Eis Mid Ht construction uses the mid Set sum rpow lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinSeriesConvergesRightHalf.lean#L22-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinSeriesConvergesRightHalf.lean#L22-L73

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_2c.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightFirstColumnPositiveStatement
import Definitions.hex_ce.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinHeightSmulInvariantStatement
import Definitions.hex_2d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinLineRepsExistStatement
import Definitions.hex_c2.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinHeightLowerBoundStatement
import Definitions.hex_44.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinLineRepsSumStatement
import Definitions.hex_1d.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinSeriesConvergesRightHalf
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.EisMidHt

theorem GlobalTheory.EisMidHt.midSet_sum_rpow_lt_top : GlobalTheory.Published.EisensteinIsotropicLine → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1)) E) (L : Submodule (𝓞 E) (Fin n → E))
    (a : GL (Fin n) (AF F ⊗[F] E)) (h : GAd σ J → ℝ), HidaSetting σ J X Y L a h →
    ∀ T, GlobalTheory.EisCT.IsTransv σ J (col0 X) T → ∀ s : ℝ, (n : ℝ) - 2 < s →
      ∑' t : GlobalTheory.EisCT.midSet σ J (col0 X) T, ENNReal.ofReal (h t.1.1 ^ s) < ⊤ := by sorry
