-- Prove2me | solution 1 for Formalism.L2.Col.clXQ_redMQ_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T00:59:20.773229+00:00
-- url     : https://prove2.me/submissions/5530ed81-5731-4347-854a-475ccf2e5954

import Definitions.hex_41.hex_d3.Def_Formalism_LocalToGlobal_Columns_ChainLawXiQ
import Definitions.hex_59.hex_8e.Def_Formalism_LocalToGlobal_Columns_XiFirstLawAllLevels
import Definitions.hex_97.hex_e2.Def_Formalism_LocalToGlobal_Columns_ChainTwOk
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
import Definitions.hex_17.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerHypAll
import Definitions.hex_7b.hex_67.Def_Formalism_LocalToGlobal_Columns_UnfoldingPhiCompLeftUnipotentSource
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {K : Type} [Field K]
namespace Formalism.L2.Col
theorem _root_.solution (n : ℕ) : redMQ P ((1 : Sp E n ≃ₗ[E] Sp E n).toLinearMap) = 1 := by
  ext l s
  show redP P ((Pi.single s (1 : E) : Sp E n) l) = _
  rw [Matrix.one_apply]
  by_cases h : l = s
  · subst h
    rw [Pi.single_eq_same, if_pos rfl, redP_one]
  · rw [Pi.single_eq_of_ne h, if_neg h, redP_zero]
end Formalism.L2.Col
