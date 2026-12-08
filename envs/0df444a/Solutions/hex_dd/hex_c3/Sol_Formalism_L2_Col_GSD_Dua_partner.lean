-- Prove2me | solution 1 for Formalism.L2.Col.GSD.Dua.partner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T17:07:14.018715+00:00
-- url     : https://prove2.me/submissions/1c49ad35-960c-4f76-a7e1-a17253e5fedd

import Definitions.hex_8c.hex_ea.Def_Formalism_LocalToGlobal_Columns_TiedValFi
import Definitions.hex_b3.hex_4e.Def_Formalism_LocalToGlobal_Columns_RecordInst
import Definitions.hex_ca.hex_6d.Def_Formalism_LocalToGlobal_Columns_TiedPer
import Theorems.hex_a6.hex_35.Thm_Formalism_L2_Col_GSD_Dua_rho_rho_inv
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm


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
open Formalism.L2.Col.GSD
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.L2.Col.GSD.Dua
variable {S S' : GSD K} (P : Dua S S') (σ : K →+* ℂ)
namespace Formalism.L2.Col.GSD.Dua
theorem _root_.solution (h : S.Ok) (φ : S.EqFun) :
    ∃ ψ : S'.EqFun, ∀ (d : S.D) (x : S.V), P.B x ((ψ : S'.D → S'.V) (P.eD d)) = S.pair ((φ : S.D → S.V) d) x := by
  choose θ hθ using fun v : S.V => P.repr (S.pair v)
  refine ⟨⟨fun d' => θ ((φ : S.D → S.V) (P.eD.symm d')), fun g' d' => ?_⟩, fun d x => ?_⟩
  · apply P.ext
    intro x
    have e0 : P.eD.symm (g' • d') = P.eG.symm g' • P.eD.symm d' := by
      rw [Equiv.symm_apply_eq, P.smul, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    show P.B x (θ ((φ : S.D → S.V) (P.eD.symm (g' • d')))) = P.B x (S'.ρ g' (θ ((φ : S.D → S.V) (P.eD.symm d'))))
    rw [hθ, e0, φ.2]
    conv_lhs => rw [← rho_rho_inv (P.eG.symm g') x]
    rw [h.inv, ← hθ, ← P.inv (P.eG.symm g'), rho_rho_inv, Equiv.apply_symm_apply]
  · show P.B x (θ ((φ : S.D → S.V) (P.eD.symm (P.eD d)))) = _
    rw [hθ, Equiv.symm_apply_apply]
end Formalism.L2.Col.GSD.Dua
