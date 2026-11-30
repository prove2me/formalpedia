-- Prove2me | solution 1 for GlobalTheory.PsiLemmaCompare.act_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:39:21.889595+00:00
-- url     : https://prove2.me/submissions/74b81ccd-89cd-455d-8c27-d051736c67f0

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_KernelCharacterDelta
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
import Theorems.hex_e2.hex_83.Thm_GlobalTheory_PsiLemmaCompare_substHom_coe
import Theorems.hex_1d.hex_b7.Thm_GlobalTheory_PsiLemmaCompare_substL_eq
import Theorems.hex_43.hex_13.Thm_GlobalTheory_PsiLemmaCompare_binom_const
import Theorems.hex_40.hex_43.Thm_GlobalTheory_PsiLemmaCompare_binom_unit_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PsiLemmaCompare
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam GlobalTheory.IndefiniteRowSideFullHecke
variable {k : Type} [Field k] {l : ℕ} [hl : Fact l.Prime] [CharP k l]
namespace GlobalTheory.PsiLemmaCompare
theorem _root_.solution (t : ℤ_[l]ˣ) (b : k⟦X⟧) :
    FrobeniusBinomialReduction.actπ k l t (b : k⸨X⸩) = ((OnePlusPowerCharacters.deltaPi k l t b : k⟦X⟧) : k⸨X⸩) := by
  rw [FrobeniusBinomialReduction.actπ, substL_eq _ (binom_const _) (binom_unit_ne t), substHom_coe]
  rfl
end GlobalTheory.PsiLemmaCompare
