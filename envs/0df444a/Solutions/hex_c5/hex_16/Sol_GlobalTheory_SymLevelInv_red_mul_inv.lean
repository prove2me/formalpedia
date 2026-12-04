-- Prove2me | solution 1 for GlobalTheory.SymLevelInv.red_mul_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:59:07.521897+00:00
-- url     : https://prove2.me/submissions/35c257d3-a619-41d2-87f9-0d2862d82608

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
import Theorems.hex_8f.hex_3d.Thm_P2M_GlobalTheory_SymLevelInv_reduction_sum__7716e76d76c7
import Theorems.hex_3b.hex_d5.Thm_GlobalTheory_SymLevelInv_mat_mul_inv
import Theorems.hex_c3.hex_cb.Thm_GlobalTheory_SymLevelInv_mat_intAt
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.SymLevelInv
open Loc LocE
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ)
variable {P q}
namespace GlobalTheory.SymLevelInv
theorem _root_.solution {k₀ rS r t n : ℕ}
    {g : Sp E (n + 0) ≃ₗ[E] Sp E (n + 0)} (hg : g ∈ JGsym P q k₀ rS r t n 0) (p p' : ℕ) (hp : p < n) :
    ∑ l ∈ Finset.range n, redP P (mat g p l) *
      redP P (mat (g⁻¹ : Sp E (n + 0) ≃ₗ[E] Sp E (n + 0)) l p') = if p = p' then 1 else 0 := by
  have hg' := inv_mem hg
  have h := congrArg (redP P) (mat_mul_inv g (p' := p') (show p < n + 0 from hp))
  rw [reduction_sum₂ P (Finset.range (n + 0)) _ fun l hl => (mat_intAt hg p l hp).mul (mat_intAt hg' l p' (Finset.mem_range.1 hl))] at h
  refine Eq.trans (Finset.sum_congr rfl fun l hl => ?_) (h.trans ?_)
  · exact (reduction_mul (mat_intAt hg p l hp) (mat_intAt hg' l p' (Finset.mem_range.1 hl))).symm
  · split_ifs
    · exact reduction_one' P
    · exact redP_zero' P
end GlobalTheory.SymLevelInv
