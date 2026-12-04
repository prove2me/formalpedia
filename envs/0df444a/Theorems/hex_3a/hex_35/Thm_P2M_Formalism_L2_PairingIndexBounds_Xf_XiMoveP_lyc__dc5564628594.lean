-- Prove2me | Theorems.hex_3a.hex_35.Thm_P2M_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_lyc__dc5564628594
-- name    : P2M_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_lyc__dc5564628594
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:47:34.976402+00:00
-- url     : https://prove2.me/theorems/3a35fd5a-f0dd-5fb5-a83b-883dd8d3ed42
-- title:
--   P2 M Formalism L2 Pairing Index Bounds Xf Xi Move P lyc  dc5564628594: P2 M Formalism L2 Pairing Index Bounds Xf Xi Move P lyc  dc5564628594
-- statement:
--   The P2 M Formalism L2 Pairing Index Bounds Xf Xi Move P lyc  dc5564628594 construction uses the P2 M Formalism L2 Pairing Index Bounds Xf Xi Move P lyc  dc5564628594 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L756-L758
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L756-L758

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
variable {N N' : ℕ}
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {p : ℕ} [hp : Fact p.Prime] {lam : Qbar →+* ℂ_[p]}
  {La₁ La : AddSubgroup (VC D N N')} {r : ℕ} {b₁ b : Fin r → Matrix (Fin N') (Fin N) D.host.E}
  {c d : Fin r → Fin r → D.host.K} {n : ℕ} {ε : 𝓞 D.host.K} {Φ : LocallyConstant (Fin r → ℤ_[p]) ℂ} {Np : ℕ}

theorem P2M_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_lyc__dc5564628594 (hId : IsIdem D lam (2 * n + 2) ε) (y : Fin r → Fin (p ^ n)) (i : Fin r) :
    Bd D lam (lyc D p n ε y i) n (-((n : ℤ) + 2)) := by sorry

alias «Formalism».«L2».«PairingIndexBounds».«Xf».«XiMoveP».«lyc₂» := P2M_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_lyc__dc5564628594
