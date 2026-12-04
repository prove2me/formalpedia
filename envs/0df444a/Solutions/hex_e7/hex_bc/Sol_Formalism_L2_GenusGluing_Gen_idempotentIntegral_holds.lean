-- Prove2me | solution 1 for Formalism.L2.GenusGluing.Gen.idempotentIntegral_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:49:42.859517+00:00
-- url     : https://prove2.me/submissions/e4039c45-9f9f-4952-93bb-71ef32fb6ee8

import Definitions.hex_78.hex_20.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GlueExists
import Definitions.hex_36.hex_e8.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_IdempotentCalculationHolds
import Theorems.hex_03.hex_d4.Thm_Formalism_L2_GenusGluing_Gen_eP_mul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GenusGluing Formalism.L2.GenusGluing.Gen
open NumberField IsDedekindDomain Matrix Formalism.L2.Col
open scoped TensorProduct
namespace Formalism.L2.GenusGluing.Gen
theorem _root_.solution : IdemInt := by
  intro F E _ _ _ _ _ v r hr u hu
  exact eP_mul_mem _ r (fun w hw => by subst hw; exact hr) u hu
end Formalism.L2.GenusGluing.Gen
