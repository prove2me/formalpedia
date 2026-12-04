-- Prove2me | solution 1 for Formalism.L2.Ker.Test.splitHyp_test
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:01:56.501876+00:00
-- url     : https://prove2.me/submissions/8e2cc2c6-b030-4340-9777-34cb1c2c7edb

import Definitions.hex_b7.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_XiIndCClass
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_3f.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LocalComponentGL
import Definitions.hex_74.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LogarithmEquivalence
import Definitions.hex_c8.hex_dc.Def_Lemmata_GeneralBFactThirdTer_Imports
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Theorems.hex_96.hex_c4.Thm_Formalism_L2_Ker_Test_isHermitian_standard_form
import Theorems.hex_f3.hex_17.Thm_Formalism_L2_Ker_Test_semi_Lp
import Theorems.hex_9a.hex_6e.Thm_Formalism_L2_Ker_Test_selfDual_Lp
import Theorems.hex_4c.hex_2f.Thm_Formalism_L2_Ker_Test_goodLat_test

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
open Formalism.L2.Ker.Test
namespace Formalism.L2.Ker.Test
theorem _root_.solution : SplitHyp H1 α1 (Lp (1 / 3)) (Lp 3) (Lp 1) :=
  ⟨isHermitian_standard_form, semi_Lp (by norm_num), semi_Lp (by norm_num), selfDual_Lp (by norm_num), selfDual_Lp (by norm_num), goodLat_test⟩
end Formalism.L2.Ker.Test
