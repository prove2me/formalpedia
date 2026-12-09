-- Prove2me | solution 1 for Formalism.L2.Col.fv_rho_prV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T00:00:36.735464+00:00
-- url     : https://prove2.me/submissions/94ce422c-fb4d-4a5d-b7ad-c78fb40ac934

import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_TiedLv
import Definitions.hex_58.hex_a8.Def_Formalism_LocalToGlobal_Columns_RecLevelLocF
import Definitions.hex_97.hex_af.Def_Formalism_LocalToGlobal_Columns_TiedFv
import Theorems.hex_a1.hex_08.Thm_Formalism_L2_DIV_resS_eq_zero_of_prV
import Theorems.hex_ec.hex_b7.Thm_Formalism_UG_P_afsplit_prV_IE
import Theorems.hex_fc.hex_e2.Thm_Formalism_UG_P_afsplit_prV_int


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.UG.P
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST : Finset (Pl E)} {π : 𝓞 E} (v : HeightOneSpectrum (𝓞 F))
namespace Formalism.L2.Col
theorem _root_.solution {P : Pl E} (hov : IsOver v P) (β : Formalism.L2.Herm.intAf F E) :
    rll_rho v P ⟨prV (E := E) v (β : E ⊗[F] Formalism.L2.Herm.Af F), afsplit_prV_int v _ β.2⟩ = resS F P β := by
  show resS F P ⟨afsplitIE v (prV (E := E) v (β : E ⊗[F] Formalism.L2.Herm.Af F)), _⟩ = resS F P β
  rw [← sub_eq_zero, ← map_sub]
  refine resS_eq_zero_of_prV P v hov _ ?_
  show prV (E := E) v (afsplitIE v (prV (E := E) v (β : E ⊗[F] Formalism.L2.Herm.Af F)) - (β : E ⊗[F] Formalism.L2.Herm.Af F)) = 0
  rw [map_sub, afsplit_prV_IE, sub_self]
end Formalism.L2.Col
