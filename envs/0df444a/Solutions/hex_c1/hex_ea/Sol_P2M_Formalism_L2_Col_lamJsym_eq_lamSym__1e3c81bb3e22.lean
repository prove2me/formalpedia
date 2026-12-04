-- Prove2me | solution 1 for P2M_Formalism_L2_Col_lamJsym_eq_lamSym__1e3c81bb3e22
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:54:49.367688+00:00
-- url     : https://prove2.me/submissions/96016b36-9220-4083-ad3b-347ea9b5ecad

import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
import Definitions.hex_81.hex_35.Def_Formalism_LocalToGlobal_HermitianForms_DefsSym
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
import Theorems.hex_c1.hex_cb.Thm_Formalism_L2_Col_lamJsym_eq_lamSym

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
namespace Formalism.L2.Col
theorem _root_.solution {κ : Type} [CommRing κ] {k' : Type} [Field k'] {K : Type} [Field K] (e : κ ≃+* k') (σ₀ : K →+* ℂ)
    (ψ : AddChar κ K) (χ : ℕ → κˣ →* Kˣ) {n k rS t j r : ℕ} (hr : r = k + 2 * rS + 1) (ht : 0 < t) (hn : r + j * t ≤ n) (h : r ≤ n)
    (M : ↥(HJsym κ n k r t j rS h)) :
    σ₀ ((lamJsym ψ χ n k r t j rS h M : Kˣ) : K) =
      Formalism.L2.Forms.lamSym (glmPsi e σ₀ ψ) (fun s => glmChi e σ₀ (χ s)) k rS t j ((M.1 : Matrix (Fin n) (Fin n) κ).map e) := by
  subst hr
  exact lamJsym_eq_lamSym e σ₀ ψ χ ht hn h M
end Formalism.L2.Col
