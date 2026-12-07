-- Prove2me | solution 1 for GlobalTheory.Unf.FlagSub.mem_Nfix_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T21:35:27.405557+00:00
-- url     : https://prove2.me/submissions/1e7c758b-87bb-4865-9c78-cb3dc1802563

import Mathlib
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Definitions.hex_01.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagSubgroupsClosedNormalCocompact
import Theorems.hex_32.hex_fa.Thm_GlobalTheory_Unf_FlagSub_fix_col_iff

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
namespace GlobalTheory.Unf.FlagSub
theorem _root_.solution (h : GA D V) (j : Fin ρ) :
    h ∈ Nfix d j ↔ h ∈ flagN d ∧ ∀ l : Fin ρ, l ≤ j → ∀ r, (mt V h ⬝ d.jX) r l = d.jX r l := by
  rw [Nfix, Subgroup.mem_inf, Subgroup.mem_iInf]
  refine and_congr Iff.rfl ⟨fun H l hl => (fix_col_iff d h l).1 (H ⟨l, hl⟩), fun H l => (fix_col_iff d h l.1).2 (H l.1 l.2)⟩
end GlobalTheory.Unf.FlagSub
