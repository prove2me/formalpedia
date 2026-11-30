-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.del_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:54:01.380445+00:00
-- url     : https://prove2.me/submissions/c6714ce6-eae7-4b9d-b050-0b24858df563

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
import Definitions.hex_fb.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZpowSmulMem
import Definitions.hex_7e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompOneAddPowMul
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Theorems.hex_be.hex_06.Thm_GlobalTheory_PsiShiftProof_delPi_comm
import Theorems.hex_08.hex_fb.Thm_GlobalTheory_PsiShiftProof_phi_eq_subst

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
namespace GlobalTheory.PsiShiftProof
theorem _root_.solution (t : ℤ_[l]ˣ) (x : k⸨X⸩) : delPi k t (phiPi k l x) = phiPi k l (delPi k t x) := by
  rw [phi_eq_subst, phi_eq_subst, delPi_comm]
end GlobalTheory.PsiShiftProof
