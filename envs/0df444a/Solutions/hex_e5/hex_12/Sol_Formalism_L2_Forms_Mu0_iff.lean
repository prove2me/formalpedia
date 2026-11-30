-- Prove2me | solution 1 for Formalism.L2.Forms.Mu0_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:17:12.017801+00:00
-- url     : https://prove2.me/submissions/23f44682-c725-4636-9fad-c9b4e42a3b81

import Definitions.hex_d1.hex_30.Def_Formalism_LocalToGlobal_HermitianForms_LastCoordinateUniformizerVectorSpansOrthogonalLi
import Definitions.hex_f3.hex_ee.Def_Formalism_LocalToGlobal_HermitianForms_TransportT
import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Theorems.hex_63.hex_0a.Thm_Formalism_L2_Forms_lamT_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {D : D7}
namespace Formalism.L2.Forms
theorem _root_.solution {u : D.what₂.Word} {eV : (D.mem u).A.vT ≃ PlT D u} {K : ClsTied u 0 (Nat.zero_le _)}
    (W : ValTied u eV 0 (Nat.zero_le _) K) (φ : (D.mem u).C.cls 0 → (D.mem u).C.Y 0 → ℂ) :
    φ ∈ (D.mem u).A.Mu0 ↔
      (fun c z => φ c (W.eY.symm z)) ∈ FiC K.lev (embT D) ((D.fm u).lam 0) K.y := by
  rw [← (D.fm u).Fi_zero, ← lamT_zero]; exact W.Fi φ
end Formalism.L2.Forms
