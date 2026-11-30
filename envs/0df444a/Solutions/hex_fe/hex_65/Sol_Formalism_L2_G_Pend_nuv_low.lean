-- Prove2me | solution 1 for Formalism.L2.G.Pend.nuv_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:45:03.594054+00:00
-- url     : https://prove2.me/submissions/ac43112b-bbaa-43a8-be27-8289a17c6c59

import Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_c5.hex_e1.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CardFilterValLt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open MvPolynomial Formalism.GradedWeylDivisibility
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]
variable (j m₀ : ℕ) (hm : m₀ + 1 = NN X.G.P.m X.t j)
  (lam : ∀ v : X.Pl, Fin (X.G.P.n' v) → Fin (m₀ + 1) → ℤ)
  (hlam : ∀ v s (i : Fin (m₀ + 1)), X.nuv v (j + 1) s (i.val + 1) = lam v s i + X.Fl.w v (j + 1) s)
variable (φ : MvPolynomial (Σ v : X.Pl, Fin (X.G.P.n' v) × (Fin (m₀ + 1) × Fin (m₀ + 1))) X.G.Kf →ₐ[X.G.Kf] DA X Kc j)
  (hφ : ∀ v s a t, φ (MvPolynomial.X ⟨v, (s, (a, t))⟩) = ySub X Kc j v s (Fin.cast hm a) (Fin.cast hm t))
namespace Formalism.L2.G.Pend
theorem _root_.solution (j : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v)) (i : ℕ) (h : i < X.G.P.m + 1) :
    X.nuv v (j + 1) s (i + 1) = X.G.P.lam0 v s ⟨i, h⟩ + X.Fl.w v (j + 1) s := by
  unfold Sys.nuv nu
  rw [if_pos ⟨by omega, by omega⟩]
  unfold lamI
  rw [dif_pos ⟨by omega, by omega⟩]
  rfl
end Formalism.L2.G.Pend
