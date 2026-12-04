-- Prove2me | solution 1 for Formalism.L2.Ker.hh_tw_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:51:50.441614+00:00
-- url     : https://prove2.me/submissions/da3d3978-4359-48bf-9fce-a9419bf326b4

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Theorems.hex_7c.hex_f1.Thm_Formalism_L2_Ker_mem_twO
import Theorems.hex_7e.hex_e7.Thm_Formalism_L2_Ker_nat_smul_mem
import Theorems.hex_ea.hex_ad.Thm_P2M_Formalism_L2_Ker_le_locP__17cc0f0443b9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
open scoped Pointwise
variable {E : Type} [Field E] [NumberField E] [StarRing E]
  {W : Type} [AddCommGroup W] [Module E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
namespace Formalism.L2.Ker
theorem _root_.solution (M : Submodule (𝓞 E) W) {c : ℕ} (hc : 0 < c) (e : HeightOneSpectrum (𝓞 E) → ℤ) (he : ∀ Q, e Q = 1 ∨ e Q = 0 ∨ e Q = -1)
    {x : W} (hx : x ∈ M) : (c : 𝓞 E) • x ∈ twist₂ M c e := by
  have hcE : (c : E) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  rw [mem_twO]
  intro Q
  rw [Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul E]
  apply le_locP'
  rcases he Q with h | h | h
  · rw [h, zpow_one, smul_smul, inv_mul_cancel₀ hcE, one_smul]; exact hx
  · rw [h, zpow_zero, inv_one, one_smul]; exact nat_smul_mem _ c hx
  · rw [h, zpow_neg_one, inv_inv]; exact nat_smul_mem _ c (nat_smul_mem _ c hx)
end Formalism.L2.Ker
