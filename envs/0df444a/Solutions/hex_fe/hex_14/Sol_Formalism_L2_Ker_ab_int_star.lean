-- Prove2me | solution 1 for Formalism.L2.Ker.ab_int_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:20:23.035813+00:00
-- url     : https://prove2.me/submissions/af70f901-ff32-40c4-914a-d6d8dd1c8d07

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_77.hex_8c.Def_Formalism_LocalToGlobal_Columns_RecLevelHost
import Definitions.hex_89.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_AbsoluteValueInertPrimes
import Theorems.hex_15.hex_cc.Thm_Formalism_L2_Ker_ab_conj_conj
import Theorems.hex_f1.hex_b5.Thm_Formalism_L2_Ker_ab_int_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.Ker
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) (r : 𝓞 E) : (conjPrime₂ P).intValuation (cO E r) = P.intValuation r := by
  refine le_antisymm (ab_int_le P r) ?_
  have := ab_int_le (conjPrime₂ P) (cO E r)
  rwa [ab_conj_conj, cO_cO] at this
end Formalism.L2.Ker
