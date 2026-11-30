-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatCpl.cpl_of_adic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:52:45.539589+00:00
-- url     : https://prove2.me/submissions/cd4c5f3f-a8a5-4960-a9f2-384590293304

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_4b.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeSubIffSum
import Definitions.hex_8d.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIsAdicComplete
import Theorems.hex_a9.hex_ed.Thm_GlobalTheory_CompanionTheory_LatCpl_smodEq_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open DividedPowers CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatCpl
namespace GlobalTheory.CompanionTheory.LatCpl
theorem _root_.solution {R : Type*} [CommRing R] (l : ℕ) (h : IsAdicComplete (Ideal.span {(l : R)}) R) : Cpl l R := by
  refine ⟨fun x hx => ?_, fun s hs => ?_⟩
  · refine h.toIsHausdorff.haus' x fun n => ?_
    obtain ⟨y, hy⟩ := hx n
    exact (smodEq_iff l n x 0).2 ⟨y, by rw [sub_zero, hy]⟩
  · have hc : ∀ {a b : ℕ}, a ≤ b → s a ≡ s b [SMOD (Ideal.span {(l : R)} ^ a • (⊤ : Submodule R R))] := by
      intro a b hab
      induction b, hab using Nat.le_induction with
      | base => exact SModEq.refl _
      | succ b hab ih =>
        refine ih.trans ?_
        obtain ⟨y, hy⟩ := hs b
        have h1 : s (b + 1) ≡ s b [SMOD (Ideal.span {(l : R)} ^ b • (⊤ : Submodule R R))] :=
          (smodEq_iff l b _ _).2 ⟨y, hy⟩
        exact (h1.mono (Submodule.smul_mono_left (Ideal.pow_le_pow_right hab))).symm
    obtain ⟨L, hL⟩ := h.toIsPrecomplete.prec' s hc
    exact ⟨L, fun n => (smodEq_iff l n _ _).1 (hL n).symm⟩
end GlobalTheory.CompanionTheory.LatCpl
