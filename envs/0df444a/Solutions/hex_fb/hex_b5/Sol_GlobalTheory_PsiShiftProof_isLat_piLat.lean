-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.isLat_piLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:57:09.568547+00:00
-- url     : https://prove2.me/submissions/657a1723-9aab-4d07-8082-ab816224d101

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
import Definitions.hex_fb.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZpowSmulMem
import Definitions.hex_7e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompOneAddPowMul
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Theorems.hex_4f.hex_99.Thm_GlobalTheory_PhiGam_Inh_isLat_stdLat
import Theorems.hex_30.hex_29.Thm_GlobalTheory_PhiGam_Inh_mem_stdLat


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
variable {k : Type} [Field k] {l : ℕ} [hl : Fact l.Prime] [CharP k l] {n : ℕ}
namespace GlobalTheory.PsiShiftProof
theorem _root_.solution : IsLat (piLat k n) := by
  refine ⟨Submodule.fg_pi fun _ => isLat_stdLat.1, ?_⟩
  rw [eq_top_iff, ← (Pi.basisFun k⸨X⸩ (Fin n)).span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨j, rfl⟩ i -
  rw [Pi.basisFun_apply, Pi.single_apply]
  split_ifs
  · exact mem_stdLat.2 ⟨1, map_one _⟩
  · exact Submodule.zero_mem _
end GlobalTheory.PsiShiftProof
