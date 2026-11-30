-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.NfX.E_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:07:59.073129+00:00
-- url     : https://prove2.me/submissions/671dce13-f15a-48cc-b93c-2cbd763027be

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_3d.hex_d6.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_ExtBasis
import Theorems.hex_0b.hex_be.Thm_PositivityTheory_Rg_Ming_NfX_E_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitWeil PositivityTheory.Tls2.Ming3
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.NfX
namespace PositivityTheory.Rg.Ming.NfX
theorem _root_.solution {R : Type*} [Semiring R] {a j : ℕ} :
    E R a a j = diagonal fun i : Fin a => if (i : ℕ) < j then 1 else 0 := by
  ext i l
  simp only [E_apply, diagonal_apply]
  by_cases h : i = l
  · subst h; simp
  · have : (i : ℕ) ≠ l := fun e => h (Fin.ext e)
    simp [h, this]
end PositivityTheory.Rg.Ming.NfX
