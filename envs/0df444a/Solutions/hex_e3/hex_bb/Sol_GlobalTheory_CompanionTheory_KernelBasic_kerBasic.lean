-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KernelBasic.kerBasic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T03:11:57.064934+00:00
-- url     : https://prove2.me/submissions/2cf70044-b1a0-4fc3-9827-77110c71a8dd

import Mathlib
import Definitions.hex_73.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_KernelL2RowsColumns
import Definitions.hex_3b.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteOfCompact
import Theorems.hex_de.hex_26.Thm_GlobalTheory_CompanionTheory_KernelBasic_support_finite
import Theorems.hex_f9.hex_0a.Thm_GlobalTheory_CompanionTheory_KernelBasic_continuous_ker
import Theorems.hex_00.hex_4a.Thm_GlobalTheory_CompanionTheory_KernelBasic_ker_mul_left
import Theorems.hex_f1.hex_19.Thm_GlobalTheory_CompanionTheory_KernelBasic_ker_mul_right
import Theorems.hex_af.hex_ee.Thm_GlobalTheory_CompanionTheory_KernelBasic_tst_adj
import Theorems.hex_76.hex_e6.Thm_GlobalTheory_CompanionTheory_KernelBasic_ker_adj
import Theorems.hex_05.hex_c0.Thm_GlobalTheory_CompanionTheory_KernelBasic_enorm_ker_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory PositivityTheory.Rg.BcB.E1
open scoped ENNReal Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KernelBasic
namespace GlobalTheory.CompanionTheory.KernelBasic
theorem _root_.solution : KerBasic := by
  intro X φ hφ
  exact ⟨support_finite X hφ.2, continuous_ker X hφ,
    fun γ hγ x y => ⟨ker_mul_left X φ hγ x y, ker_mul_right X φ hγ x y⟩,
    tst_adj X hφ, ker_adj X hφ.2, enorm_ker_le X hφ.2⟩
end GlobalTheory.CompanionTheory.KernelBasic
