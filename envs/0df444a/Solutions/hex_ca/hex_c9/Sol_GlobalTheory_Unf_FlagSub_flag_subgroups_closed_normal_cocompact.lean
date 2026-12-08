-- Prove2me | solution 1 for GlobalTheory.Unf.FlagSub.flag_subgroups_closed_normal_cocompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T01:16:30.721048+00:00
-- url     : https://prove2.me/submissions/c4b1a7a8-22d8-49e9-8f5a-0c9df8eb1f55

import Mathlib
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Definitions.hex_01.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagSubgroupsClosedNormalCocompact
import Theorems.hex_64.hex_44.Thm_GlobalTheory_Unf_FlagSub_isClosed_fixer
import Theorems.hex_5b.hex_3e.Thm_GlobalTheory_Unf_FlagSub_isClosed_centre
import Theorems.hex_da.hex_e9.Thm_GlobalTheory_Unf_FlagSub_radX_normal
import Theorems.hex_1d.hex_31.Thm_GlobalTheory_Unf_FlagSub_centre_le
import Theorems.hex_0c.hex_cf.Thm_GlobalTheory_Unf_FlagSub_centre_normal
import Theorems.hex_b6.hex_95.Thm_GlobalTheory_Unf_FlagSub_Nfix_le
import Theorems.hex_72.hex_d4.Thm_GlobalTheory_Unf_FlagSub_Nfix_normal
import Theorems.hex_58.hex_1a.Thm_GlobalTheory_Unf_FlagSub_isClosed_flagN
import Theorems.hex_26.hex_e1.Thm_GlobalTheory_Unf_FlagSub_centre_cocompact
import Theorems.hex_92.hex_df.Thm_GlobalTheory_Unf_FlagSub_radX_cocompact
import Theorems.hex_f5.hex_8a.Thm_GlobalTheory_Unf_FlagSub_Nfix_cocompact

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
theorem _root_.solution : ∀ (D : D7) (V V₀ : HSp D) (ρ : ℕ) (d : HypDec V V₀ ρ),
    IsClosed (flagN d : Set (GA D V)) ∧ ∀ M : Subgroup (GA D V), (M = centre d ∨ M = radX d ∨ ∃ j, M = Nfix d j) →
      M ≤ flagN d ∧ IsClosed (M : Set (GA D V)) ∧ (M.subgroupOf (flagN d)).Normal ∧
        ∃ K : Set M, IsCompact K ∧ ∀ m, ∃ γ ∈ (GQ V).subgroupOf M, ∃ k ∈ K, m = γ * k := by
  intro D V V₀ ρ d
  refine ⟨isClosed_flagN d, ?_⟩
  rintro M (rfl | rfl | ⟨j, rfl⟩)
  · exact ⟨centre_le d, isClosed_centre d, centre_normal d, centre_cocompact d⟩
  · refine ⟨inf_le_left, ?_, radX_normal d, radX_cocompact d⟩
    rw [radX, Subgroup.coe_inf]
    exact (isClosed_flagN d).inter (isClosed_fixer _)
  · refine ⟨Nfix_le d j, ?_, Nfix_normal d j, Nfix_cocompact d j⟩
    rw [Nfix, Subgroup.coe_inf, Subgroup.coe_iInf]
    exact (isClosed_flagN d).inter (isClosed_iInter fun _ => isClosed_fixer _)
end GlobalTheory.Unf.FlagSub
