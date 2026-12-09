-- Prove2me | solution 1 for Formalism.L2.Col.hd_Lsh_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T18:41:43.846646+00:00
-- url     : https://prove2.me/submissions/62c505b9-c74c-45ea-9d14-6ed24b4ac90b

import Definitions.hex_30.hex_59.Def_Formalism_LocalToGlobal_Columns_HermitianFormLastCoordinateUniformizerVectorSelf
import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_TiedLv
import Definitions.hex_64.hex_71.Def_Formalism_LocalToGlobal_Columns_TiedHDisc
import Theorems.hex_d5.hex_3a.Thm_Formalism_L2_Col_hd_crt
import Theorems.hex_2d.hex_a1.Thm_Formalism_L2_Col_Deco_Ok_Lsh_quot_L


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
theorem _root_.solution {n : ℕ} {SG : Finset (Pl E)} (dd : DecoSet E n ST SG) (hB : BasePi ST π) (hT : π * cO E π = (T : 𝓞 E))
    (hc : ∀ P Q : ST, Q.1 ≠ conjPrime₂ P.1) :
    Nonempty ((dd.1.Lsh ⧸ dd.1.L.submoduleOf dd.1.Lsh) ≃ₗ[𝓞 E] (𝓞 E ⧸ Ideal.span {(T : 𝓞 E)})) := by
  obtain ⟨e1⟩ := dd.2.Lsh_quot_L hc
  obtain ⟨e2⟩ := hd_crt hB hT hc
  exact ⟨e1.trans e2.symm⟩
end Formalism.L2.Col
