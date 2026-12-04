-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiMoveP.mem_of_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:50:23.422064+00:00
-- url     : https://prove2.me/submissions/9d1bcff7-ead5-4a88-8bd2-c76f14a87473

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
variable (D : D7)
variable {p : ℕ} [hp : Fact p.Prime] (lam : Qbar →+* ℂ_[p])
namespace Formalism.L2.PairingIndexBounds.Xf.XiMoveP
theorem _root_.solution {V : Type*} [AddCommGroup V] [Module ℂ V] (S : AddSubgroup V) {x : V} {s N : ℕ}
    (hs : Nat.Coprime s p) (h1 : (s : ℂ) • x ∈ S) (h2 : ((p : ℂ) ^ N) • x ∈ S) : x ∈ S := by
  have hcop : IsCoprime (s : ℤ) ((p ^ N : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr (hs.pow_right N)
  obtain ⟨u, v, huv⟩ := hcop
  have huvC : (u : ℂ) * s + (v : ℂ) * (p : ℂ) ^ N = 1 := by exact_mod_cast huv
  have : x = u • ((s : ℂ) • x) + v • (((p : ℂ) ^ N) • x) := by
    rw [← Int.cast_smul_eq_zsmul ℂ u, ← Int.cast_smul_eq_zsmul ℂ v, smul_smul, smul_smul, ← add_smul, huvC,
      one_smul]
  rw [this]
  exact add_mem (zsmul_mem h1 u) (zsmul_mem h2 v)
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
