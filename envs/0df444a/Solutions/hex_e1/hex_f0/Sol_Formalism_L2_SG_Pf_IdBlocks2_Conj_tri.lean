-- Prove2me | solution 1 for Formalism.L2.SG.Pf.IdBlocks2.Conj.tri
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:07:52.306187+00:00
-- url     : https://prove2.me/submissions/d39341ab-08a1-4469-9415-8e80557566b3

import Definitions.hex_58.hex_0e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DistinctWordsDistinctParameters
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_2d.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagClassConstancy_FlagOfInSFRight
import Definitions.hex_b9.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SubOneMulVecFix
import Definitions.hex_cb.hex_5e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeviTens
import Definitions.hex_9a.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdCellOffCHoldsOfVol
import Theorems.hex_60.hex_38.Thm_Formalism_L2_SG_Pf_IdBlocks2_Conj_Xl_mono
import Theorems.hex_96.hex_a3.Thm_Formalism_L2_SG_Pf_IdBlocks2_Conj_e_mem
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_75.hex_50.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_zero
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_8d.hex_d0.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_zero
import Theorems.hex_42.hex_0b.Thm_P2M_Formalism_MainNotions_S_Lem_Comparison__e_mem_1442a80150cc
import Theorems.hex_8c.hex_00.Thm_PI_SchurPlaces_LeviLA_e_mem
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.L2.SG.HidaSetting
open scoped Classical
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.IdBlocks2 Formalism.L2.SG.Pf.IdBlocks2.Conj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.IdBlocks2.Conj
theorem _root_.solution (G : Fin D.R.rS → (VS D).V) (a : ℕ) (h : ∀ c : Fin D.R.rS, c.1 < a → G c - X.eX c ∈ Xl X c.1) :
    Submodule.span D.host.E (G '' {c | c.1 < a}) = Xl X a := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨c, hc, rfl⟩
    have : G c = X.eX c + (G c - X.eX c) := by abel
    rw [this]
    exact Submodule.add_mem _ (e_mem X c hc) (Xl_mono X (le_of_lt hc) (h c hc))
  · induction a with
    | zero =>
      rw [Xl, Submodule.span_le]
      rintro _ ⟨c, hc, rfl⟩
      exact absurd hc (Nat.not_lt_zero _)
    | succ a ih =>
      have ih' := ih (fun c hc => h c (Nat.lt_succ_of_lt hc))
      have hmono : Submodule.span D.host.E (G '' {c | c.1 < a}) ≤
          Submodule.span D.host.E (G '' {c | c.1 < a + 1}) :=
        Submodule.span_mono (Set.image_mono fun c (hc : c.1 < a) => Nat.lt_succ_of_lt hc)
      rw [Xl, Submodule.span_le]
      rintro _ ⟨c, hc, rfl⟩
      by_cases hca : c.1 < a
      · exact hmono (ih' (e_mem X c hca))
      · have hce : c.1 = a := by
          have : c.1 < a + 1 := hc
          omega
        have hG : G c ∈ Submodule.span D.host.E (G '' {c | c.1 < a + 1}) := Submodule.subset_span ⟨c, hc, rfl⟩
        have hd : G c - X.eX c ∈ Submodule.span D.host.E (G '' {c | c.1 < a + 1}) := by
          have := h c hc
          rw [hce] at this
          exact hmono (ih' this)
        have : X.eX c = G c - (G c - X.eX c) := by abel
        show X.eX c ∈ _
        rw [this]
        exact Submodule.sub_mem _ hG hd
end Formalism.L2.SG.Pf.IdBlocks2.Conj
