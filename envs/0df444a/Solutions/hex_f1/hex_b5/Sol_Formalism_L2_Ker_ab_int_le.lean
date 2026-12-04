-- Prove2me | solution 1 for Formalism.L2.Ker.ab_int_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:10:47.400208+00:00
-- url     : https://prove2.me/submissions/325b60b4-97f2-4c8e-a35d-38c25895fa50

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_77.hex_8c.Def_Formalism_LocalToGlobal_Columns_RecLevelHost
import Definitions.hex_89.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_AbsoluteValueInertPrimes
import Theorems.hex_bf.hex_03.Thm_Formalism_L2_Ker_ab_int_exp
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Ker_ab_pow_conj
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) (r : 𝓞 E) : (conjPrime₂ P).intValuation (cO E r) ≤ P.intValuation r := by
  by_cases hr : r = 0
  · rw [hr, map_zero, map_zero, map_zero]
  · obtain ⟨k, hk⟩ := ab_int_exp P hr
    rw [hk]
    exact ((conjPrime₂ P).intValuation_le_pow_iff_mem _ _).2 (ab_pow_conj P k ((P.intValuation_le_pow_iff_mem _ _).1 hk.le))
end Formalism.L2.Ker
