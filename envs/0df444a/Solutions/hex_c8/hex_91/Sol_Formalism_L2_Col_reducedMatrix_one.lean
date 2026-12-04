-- Prove2me | solution 1 for Formalism.L2.Col.reducedMatrix_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:19:49.690357+00:00
-- url     : https://prove2.me/submissions/3cb96710-998b-4ba7-9135-c7e5084307d1

import Definitions.hex_89.hex_bf.Def_Formalism_LocalToGlobal_Columns_ChainOneB
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Theorems.hex_a1.hex_d5.Thm_Formalism_L2_Col_redP_one
import Theorems.hex_a8.hex_b8.Thm_Formalism_L2_Col_redP_zero
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {n c : ℕ} : ob2M P q (1 : Sp E (n + c) ≃ₗ[E] Sp E (n + c)) = 1 := by
  ext l l'
  unfold ob2M
  rw [show (1 : Sp E (n + c) ≃ₗ[E] Sp E (n + c)) (Pi.single l' 1) = Pi.single l' 1 from rfl, Matrix.one_apply]
  by_cases h : l = l'
  · subst h
    rw [Pi.single_eq_same, if_pos rfl, sub_self, zpow_zero, mul_one, redP_one]
  · rw [Pi.single_eq_of_ne h, if_neg h, zero_mul, redP_zero]
end Formalism.L2.Col
