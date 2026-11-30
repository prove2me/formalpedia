-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.mem_Dp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:46:40.661848+00:00
-- url     : https://prove2.me/submissions/d53097e7-a504-4cb2-bf1e-d7b59a0c184a

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
import Definitions.hex_fb.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZpowSmulMem
import Definitions.hex_7e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompOneAddPowMul
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Theorems.hex_30.hex_29.Thm_GlobalTheory_PhiGam_Inh_mem_stdLat
import Theorems.hex_b9.hex_51.Thm_GlobalTheory_PhiGam_mem_sh_iff_exists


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
variable {k : Type} [Field k]
namespace GlobalTheory.PsiShiftProof
theorem _root_.solution {s : ℤ} {x : k⸨X⸩} : x ∈ Dp k s ↔ ∃ b : k⟦X⟧, x = vv k ^ s * (b : k⸨X⸩) := by
  rw [Dp, mem_sh_iff_exists]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨b, rfl⟩ := mem_stdLat.1 hy
    exact ⟨b, rfl⟩
  · rintro ⟨b, rfl⟩
    exact ⟨b, mem_stdLat.2 ⟨b, rfl⟩, rfl⟩
end GlobalTheory.PsiShiftProof
