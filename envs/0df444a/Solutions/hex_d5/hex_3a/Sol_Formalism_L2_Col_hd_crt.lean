-- Prove2me | solution 1 for Formalism.L2.Col.hd_crt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T17:38:14.728319+00:00
-- url     : https://prove2.me/submissions/b09aad00-5ab0-440c-a417-ae72a37194a4

import Definitions.hex_30.hex_59.Def_Formalism_LocalToGlobal_Columns_HermitianFormLastCoordinateUniformizerVectorSelf
import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_TiedLv
import Definitions.hex_64.hex_71.Def_Formalism_LocalToGlobal_Columns_TiedHDisc
import Theorems.hex_4c.hex_0e.Thm_Formalism_L2_Col_hd_red_surjective
import Theorems.hex_07.hex_ca.Thm_Formalism_L2_Col_hd_red_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {ST : Finset (Pl E)} {π : 𝓞 E} {T : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hB : BasePi ST π) (hT : π * cO E π = (T : 𝓞 E)) (hc : ∀ P Q : ST, Q.1 ≠ conjPrime₂ P.1) :
    Nonempty ((𝓞 E ⧸ Ideal.span {(T : 𝓞 E)}) ≃ₗ[𝓞 E]
      ((∀ P : ST, 𝓞 E ⧸ P.1.asIdeal) × (∀ P : ST, 𝓞 E ⧸ (conjPrime₂ P.1).asIdeal))) :=
  ⟨(Submodule.quotEquivOfEq _ _ (hd_red_ker hB hT).symm).trans ((hd_red ST).quotKerEquivOfSurjective (hd_red_surjective hc))⟩
end Formalism.L2.Col
