-- Prove2me | solution 1 for Formalism.L2.Th1.H.fourth_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-24T11:26:42.264851+00:00
-- url     : https://prove2.me/submissions/b297306f-ad79-47c6-9bcd-50f6195832e2

import Definitions.hex_cc.hex_f2.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_LineTransport
import Definitions.hex_d1.hex_7b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_ProductThetaMem
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_3f.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LocalComponentGL
import Definitions.hex_f7.hex_78.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlockFirstBlockEmb
import Theorems.hex_83.hex_84.Thm_Formalism_L2_Th1_H_fourfoldTensorMem
import Theorems.hex_c1.hex_d0.Thm_Formalism_L2_Th1_H_FourthRoot_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H
namespace Formalism.L2.Th1.H
theorem _root_.solution : FourthRoot := FourthRoot_of fourfoldTensorMem
end Formalism.L2.Th1.H
