-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.map_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:12:14.545562+00:00
-- url     : https://prove2.me/submissions/57ed90e0-749f-4fe7-baac-85dd065daff0

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Definitions.hex_be.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPullBasis
import Theorems.hex_61.hex_22.Thm_GlobalTheory_PsiShiftProof_iota_mem
import Theorems.hex_41.hex_d6.Thm_GlobalTheory_PsiShiftProof_Dp_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PsiShiftProof
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam GlobalTheory.PhiGam.Inh GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters GlobalTheory.PsiLemmaCompare
variable {k : Type} [Field k] {l : ℕ} [hl : Fact l.Prime] [CharP k l]
  {R : RingPG k l} {ι : k⸨X⸩ →ₐ[k] k⸨X⸩} (hι : IsCyclotomic R ι)
include hι
variable {ψ : k⸨X⸩ →ₗ[k] k⸨X⸩} (hψ : ∀ x, ι (ψ x) = psiPi k l (ι x))
include hψ
variable {n : ℕ} (h5 : 5 ≤ l) (G : Matrix (Fin n) (Fin n) k⸨X⸩) (hG : ∀ i m, (G - 1) i m ∈ Dp k 1)
include h5 hG
omit hψ
namespace GlobalTheory.PsiShiftProof
theorem _root_.solution (i m : Fin n) : (G.map ι - 1) i m ∈ Dp k 2 := by
  have : (G.map ι - 1) i m = ι ((G - 1) i m) := by
    simp [Matrix.one_apply, apply_ite ι]
  rw [this]
  exact Dp_mono (by omega) (iota_mem hι (hG i m))
end GlobalTheory.PsiShiftProof
