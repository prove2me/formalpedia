-- Prove2me | solution 1 for GlobalTheory.Unf.FlagSub.exists_pick
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T21:09:56.776474+00:00
-- url     : https://prove2.me/submissions/3bf34aa0-47f1-4745-8341-2055df1f5a6e

import Mathlib
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Definitions.hex_01.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagSubgroupsClosedNormalCocompact
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_b9.hex_c3.Thm_GlobalTheory_MixModel_lattice_Mx
import Theorems.hex_a7.hex_42.Thm_GlobalTheory_MixModel_mem_ratMx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
noncomputable section
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.FlagSub
variable {D : D7} {V V₀ : HSp D} {ρ : ℕ} (d : HypDec V V₀ ρ)
variable {D : D7} {V V₀ : HSp D} {ρ : ℕ} (d : HypDec V V₀ ρ)
attribute [local instance] GlobalTheory.Unf.FlagSub.topRingAE
attribute [local instance] GlobalTheory.Unf.FlagSub.t2AE
attribute [local instance] GlobalTheory.Unf.FlagSub.topAddAE
attribute [local instance] GlobalTheory.Unf.FlagSub.contSubVec
attribute [local instance] GlobalTheory.Unf.FlagSub.contSubMx
attribute [local instance] GlobalTheory.Unf.FlagSub.t2Mx
attribute [local instance] GlobalTheory.Unf.FlagSub.topGrpGA
namespace GlobalTheory.Unf.FlagSub
theorem _root_.solution (D : D7) : ∃ C : Set (AE D), IsCompact C ∧ ∃ pick : AE D → D.host.E, pick 0 = 0 ∧
    ∀ a, incA D (pick a) + a ∈ C := by
  obtain ⟨-, -, -, -, -, K1, hK1, hcov⟩ := lattice_Mx D 1 1
  refine ⟨(fun M : Mx D 1 1 => M 0 0) '' K1 ∪ {0},
    (hK1.image ((continuous_apply 0).comp (continuous_apply 0))).union isCompact_singleton, ?_⟩
  have hpick : ∀ a : AE D, ∃ e : D.host.E, (a = 0 → e = 0) ∧ incA D e + a ∈ (fun M : Mx D 1 1 => M 0 0) '' K1 ∪ {0} := by
    intro a
    by_cases ha : a = 0
    · refine ⟨0, fun _ => rfl, Or.inr ?_⟩
      rw [ha, map_zero, add_zero]
      rfl
    · obtain ⟨γ, hγ, hk⟩ := hcov (Matrix.of fun _ _ => a)
      obtain ⟨g, rfl⟩ := mem_ratMx.1 hγ
      exact ⟨g 0 0, fun h => absurd h ha, Or.inl ⟨_, hk, rfl⟩⟩
  choose pick h0 hp using hpick
  exact ⟨pick, h0 0 rfl, hp⟩
end GlobalTheory.Unf.FlagSub
