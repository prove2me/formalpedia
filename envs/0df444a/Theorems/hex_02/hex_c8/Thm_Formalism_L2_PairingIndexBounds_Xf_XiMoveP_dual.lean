-- Prove2me | Theorems.hex_02.hex_c8.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_dual
-- name    : Formalism.L2.PairingIndexBounds.Xf.XiMoveP.dual
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:47:39.492978+00:00
-- url     : https://prove2.me/theorems/02c87132-f4df-5341-986c-05fe18d6dbb9
-- title:
--   Xi Move P: dual
-- statement:
--   The Xi Move P construction uses the dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L442-L499
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L442-L499

import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Definitions.hex_e7.hex_df.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Xf Formalism.L2.PairingIndexBounds.Xf.XiMoveP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.PairingIndexBounds.Xf.XiOneP
variable {D : D7} {N N' : ℕ} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
variable {p : ℕ} [hp : Fact p.Prime] (lam : Qbar →+* ℂ_[p]) {r : ℕ}

theorem Formalism.L2.PairingIndexBounds.Xf.XiMoveP.dual {A B : AddSubgroup (VC D N N')} {f g : Fin r → Matrix (Fin N') (Fin N) D.host.E}
    (hA : LB D cc δ p A f) (hB : LB D cc δ p B g) {m0 : ℕ} (hm0 : 1 ≤ m0) {ε : 𝓞 D.host.K}
    (hId : IsIdem D lam m0 ε) {Np : ℕ} (hcom : ∀ v ∈ B, ((p : ℂ) ^ Np) • v ∈ A)
    {c d : Fin r → Fin r → D.host.K} (hc : ∀ j, ee D cc δ g j = cv D cc δ f (fun i => c i j))
    (hd : ∀ i, ee D cc δ f i = cv D cc δ g (fun j => d j i)) (t : ℕ)
    (hbd : ∀ i j, ‖tKc D lam (c i j)‖ ≤ (p : ℝ) ^ (t : ℤ)) (i j : Fin r) :
    ‖tK D lam (d j i)‖ ≤ (p : ℝ) ^ (t : ℤ) := by sorry
