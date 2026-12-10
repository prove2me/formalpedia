-- Prove2me | solution 1 for Formalism.L2.Col.til_tmv_diaT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T04:46:52.508558+00:00
-- url     : https://prove2.me/submissions/3ee3ad9c-ac1f-4c89-ad99-90b78f694753

import Definitions.hex_40.hex_e8.Def_Formalism_LocalToGlobal_Columns_TiedTilA
import Definitions.hex_8b.hex_3b.Def_Formalism_LocalToGlobal_Columns_TiedXpT
import Definitions.hex_e1.hex_8c.Def_Formalism_LocalToGlobal_Columns_TiedTilB
import Theorems.hex_7a.hex_1a.Thm_Formalism_L2_Col_conj_piT_notMem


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {X : Fields} {Pr : Primes X}
namespace Formalism.L2.Col
theorem _root_.solution (hPr : Pr.Ok) (u : Pr.Word) (P : Pr.vT u) :
    ((diaT u P : (𝓞 X.E ⧸ P.1.asIdeal)ˣ) : 𝓞 X.E ⧸ P.1.asIdeal) = Ideal.Quotient.mk P.1.asIdeal (cO X.E (Pr.piT u)) := by
  have := P.1.isMaximal
  let _ := Ideal.Quotient.field P.1.asIdeal
  have hu : IsUnit (Ideal.Quotient.mk P.1.asIdeal (X.conjO (Pr.piT u))) :=
    (mk_ne_zero (conj_piT_notMem hPr u P)).isUnit
  unfold diaT
  rw [dif_pos hu]
  rfl
end Formalism.L2.Col
