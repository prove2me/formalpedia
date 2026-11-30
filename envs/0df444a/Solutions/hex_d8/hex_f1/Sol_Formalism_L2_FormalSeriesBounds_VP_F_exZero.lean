-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VP.F_exZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T05:32:09.21443+00:00
-- url     : https://prove2.me/submissions/768aeceb-2cf6-42ce-84e8-61c7f4fb3787

import Definitions.hex_57.hex_1f.Def_Formalism_LocalToGlobal_CharacterGerms_PullbackLogCoordsEvalZero
import Definitions.hex_15.hex_95.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCartFB
import Definitions.hex_ac.hex_2f.Def_Formalism_LocalToGlobal_CharacterGerms_ValuationEqPairOfUnitGerm
import Theorems.hex_b9.hex_a3.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_e
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_e3.hex_84.Thm_Formalism_L2_FormalSeriesBounds_VP_hs
import Theorems.hex_f0.hex_57.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_X
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.VP
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
variable (Y : FBChart C V O dd)
namespace Formalism.L2.FormalSeriesBounds.VP
theorem _root_.solution (k : Fin dd) : MvPowerSeries.subst (exZero Y) (Y.B.G.F k) = e Y k := by

  set u : Fin 1 × Fin dd → MvPowerSeries (Fin dd) C := fun q => un1 (Y.ex q.2) with hu_def
  have hu : MvPowerSeries.HasSubst u := hs (fun q => cc_e Y q.2)
  have hz : MvPowerSeries.HasSubst (exZero Y) := hs (fun q => by
    unfold exZero
    split_ifs
    · exact cc_e Y q.2
    · simp)
  have hsw : MvPowerSeries.HasSubst
      (fun q : Fin 2 × Fin dd => (![pt C dd 1, pt C dd 0] : Fin 2 → Pt C 2 dd) q.1 q.2) :=
    hs (fun q => by
      rcases q with ⟨i, j⟩
      fin_cases i <;> exact MvPowerSeries.constantCoeff_X _)
  have hun : MvPowerSeries.HasSubst
      (fun q : Fin 2 × Fin dd => (![0, pt C dd 0] : Fin 2 → Pt C 1 dd) q.1 q.2) :=
    hs (fun q => by
      rcases q with ⟨i, j⟩
      fin_cases i
      · simp
      · exact MvPowerSeries.constantCoeff_X _)
  have hu0 : MvPowerSeries.subst u (0 : MvPowerSeries (Fin 1 × Fin dd) C) = 0 := by
    rw [← MvPowerSeries.coe_substAlgHom hu, map_zero]
  have hz0 : MvPowerSeries.subst (exZero Y) (0 : PS C 2 dd) = 0 := by
    rw [← MvPowerSeries.coe_substAlgHom hz, map_zero]
  have h1 := Y.B.G.comm k
  have h2 := congrArg (MvPowerSeries.subst u) (Y.B.G.unit k)
  unfold ev at h1 h2
  rw [← h1, MvPowerSeries.subst_comp_subst_apply hsw hz]
  rw [MvPowerSeries.subst_comp_subst_apply hun hu, MvPowerSeries.subst_X hu] at h2
  show _ = u (0, k)
  convert h2 using 2
  funext q
  rcases q with ⟨i, j⟩
  fin_cases i
  · simp [pt, MvPowerSeries.subst_X hz, exZero, hu0]
  · show MvPowerSeries.subst (exZero Y) (MvPowerSeries.X ((0 : Fin 2), j)) =
      MvPowerSeries.subst u (MvPowerSeries.X ((0 : Fin 1), j))
    rw [MvPowerSeries.subst_X hz, MvPowerSeries.subst_X hu]
    simp [exZero, u]
end Formalism.L2.FormalSeriesBounds.VP
