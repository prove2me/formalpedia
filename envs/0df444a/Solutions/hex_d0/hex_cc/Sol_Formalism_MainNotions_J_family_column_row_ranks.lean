-- Prove2me | solution 1 for Formalism.MainNotions.J.family_column_row_ranks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:51:45.63345+00:00
-- url     : https://prove2.me/submissions/b9fafe1b-f3cc-404c-b351-4ef9108919ea

import Mathlib
import Definitions.hex_7d.hex_13.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLb
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_b7.hex_4d.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLe
import Theorems.hex_d4.hex_ab.Thm_Formalism_MainNotions_J_column_row_ranks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open NumberField Formalism.HermitianLatticesTheory Formalism.BasicNotions
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.J
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (C0 Cg cb Cu cT CT : ℝ)
    (h : S.OwnEv Fm fun C' Cl x i => LocalBesselAndTopKernel.hyp (Fm.D x i) (Fm.L x i) C0 C' Cl Cg cb Cu cT CT →
      (∃ Lv : LevelData (Fm.D x i), StandardLattice.Conclusion4f (Fm.D x i) Lv) ∧ StandardLattice.VolumeEqMass₂ (Fm.D x i) ∧ StandardLattice.FactDstar (Fm.D x i) ∧
        ColHyp (Fm.D x i) ∧ IdxColTie (Fm.D x i) ∧ IdxRowTie (Fm.D x i)) :
    LocalBesselAndTopKernel.FamilyRanksHypothesis Fm C0 Cg cb Cu cT CT := by
  obtain ⟨x0, hx0⟩ := h
  refine ⟨x0, fun x hx i hh => ?_⟩
  obtain ⟨⟨Lv, h4⟩, h2, hD, hc, t1, t2⟩ := hx0 x hx i hh
  exact column_row_ranks _ Lv h4 h2 hD hc t1 t2
end Formalism.MainNotions.J
