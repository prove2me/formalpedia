-- Prove2me | solution 2 for GlobalTheory.T.wachKernel_intersection_free_of_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:18:17.107711+00:00
-- url     : https://prove2.me/submissions/76f28f74-30ee-4998-9723-f1a1fd94ec58

import Mathlib
import Definitions.hex_62.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachKernelIntersectionFreeOfBaseChange
import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_f2.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachKernelIntersectionFreeOfBaseChangeStatement
import Theorems.hex_de.hex_36.Thm_GlobalTheory_WachKernel_kernel_freeA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; ∀ (T₀ T₁ T₂ : Lt K LL) (ι : LatHom T₀.L T₁.L) (π : LatHom T₁.L T₂.L), IsCrys ((D.loc l).PD K) T₀.ρ → IsCrys ((D.loc l).PD K) T₁.ρ → IsCrys ((D.loc l).PD K) T₂.ρ → IsSESLat (Qp := ℚ_[l]) ι π → IsBaseChange W.EE ((W.N T₁).comap ((W.map ι).restrictScalars (AA K LL))).subtype → FreeA W T₀ ((W.N T₁).comap ((W.map ι).restrictScalars (AA K LL))) := by
  first | exact @GlobalTheory.WachKernel.kernel_freeA | exact GlobalTheory.WachKernel.kernel_freeA | (intros; apply GlobalTheory.WachKernel.kernel_freeA <;> assumption)
end _root_.GlobalTheory.T
