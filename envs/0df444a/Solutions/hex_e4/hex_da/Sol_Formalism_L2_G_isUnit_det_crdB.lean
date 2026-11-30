-- Prove2me | solution 1 for Formalism.L2.G.isUnit_det_crdB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:33:44.310546+00:00
-- url     : https://prove2.me/submissions/71ba2618-b3c4-4401-88bb-1dd6228eeaad

import Definitions.hex_ca.hex_9e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_CmpHyp0P
import Definitions.hex_f9.hex_07.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IsUnitDetBlockPreimage
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.L2.G.Cmp Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix MvPolynomial
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {Tau : Type} [Fintype Tau] {p : ℕ}
namespace Formalism.L2.G
theorem _root_.solution (emb : Tau → E →+* ℂ) (B : GL (Fin n) E) (τ : Tau) : IsUnit (crdB emb B τ).det := by
  have h1 : (crdB emb B τ).det = emb τ ((B⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).det :=
    (RingHom.map_det (emb τ) _).symm
  rw [h1]
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit (B⁻¹ : GL (Fin n) E))).map (emb τ)
end Formalism.L2.G
