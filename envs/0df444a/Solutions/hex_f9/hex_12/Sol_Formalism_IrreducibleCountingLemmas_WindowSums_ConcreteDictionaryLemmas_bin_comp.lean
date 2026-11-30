-- Prove2me | solution 1 for Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas.bin_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T05:40:13.980963+00:00
-- url     : https://prove2.me/submissions/b8c1f824-3859-46c1-944c-8eba7c99c90a

import Definitions.hex_0e.hex_cb.Def_Formalism_PadicSubsetSums_CentralIdempotents_GL2UnipotentBruhatDecomposition
import Definitions.hex_e5.hex_d4.Def_Formalism_PadicSubsetSums_StableGradedCounts_ConcreteDictionaryHolds
import Theorems.hex_25.hex_55.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_ConcreteDictionaryLemmas_ode_unique
import Theorems.hex_db.hex_8c.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_ConcreteDictionaryLemmas_bin_ode
import Theorems.hex_a3.hex_3d.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_ConcreteDictionaryLemmas_brk_const
import Theorems.hex_f1.hex_14.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_ConcreteDictionaryLemmas_brk_hasSubst
import Theorems.hex_0a.hex_81.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_ConcreteDictionaryLemmas_const_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.IrreducibleCountingLemmas Formalism.IrreducibleCountingLemmas.WindowSums
open Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas
open PowerSeries
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas
theorem _root_.solution (a b : ℤ_[l]) :
    subst (brk l b) (binomialSeries ℤ_[l] a) = binomialSeries ℤ_[l] (a * b) := by
  have hs := brk_hasSubst b
  apply ode_unique (a * b) _ _ _ (bin_ode _)
  · rw [const_subst _ _ (brk_const b)]; simp
  · rw [derivative_subst hs]
    have h1 : d⁄dX ℤ_[l] (brk l b) = d⁄dX ℤ_[l] (binomialSeries ℤ_[l] b) := by
      simp [brk]
    have h2 : (1 + X : PowerSeries ℤ_[l]).subst (brk l b) = binomialSeries ℤ_[l] b := by
      rw [subst_add hs, subst_X hs, ← map_one C, subst_C]
      simp [brk]
    have h3 := congrArg (subst (brk l b)) (bin_ode a)
    rw [subst_mul hs, subst_mul hs, h2, subst_C] at h3
    have h4 := bin_ode b
    rw [h1]
    calc (1 + X) * (subst (brk l b) (d⁄dX ℤ_[l] (binomialSeries ℤ_[l] a)) *
            d⁄dX ℤ_[l] (binomialSeries ℤ_[l] b))
        = subst (brk l b) (d⁄dX ℤ_[l] (binomialSeries ℤ_[l] a)) *
            ((1 + X) * d⁄dX ℤ_[l] (binomialSeries ℤ_[l] b)) := by ring
      _ = C b * (binomialSeries ℤ_[l] b *
            subst (brk l b) (d⁄dX ℤ_[l] (binomialSeries ℤ_[l] a))) := by rw [h4]; ring
      _ = _ := by
        rw [h3, map_mul]
        have : (MvPowerSeries.C a : MvPowerSeries Unit ℤ_[l]) = (C a : PowerSeries ℤ_[l]) := rfl
        rw [this]; ring
end Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas
