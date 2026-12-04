-- Prove2me | solution 1 for PositivityTheory.KCo.rmL_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T04:11:11.821982+00:00
-- url     : https://prove2.me/submissions/10e34ca8-3e2d-43f9-8688-4e52443d5d38

import Definitions.hex_66.hex_42.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_KdMulRight
import Definitions.hex_db.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ExistsEqMulApplyZero
import Definitions.hex_0b.hex_b9.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_KdExistsInv
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.KCo
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SplitFlip Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {k : Type} [Field k] {α β : Type} [Fintype α] [Fintype β]
variable [TopologicalSpace k] [ValuativeRel k] [IsNonarchimedeanLocalField k]
variable [DecidableEq β]
namespace PositivityTheory.KCo
theorem _root_.solution (g : GL β k) {Φ : (α × β → k) → ℂ} (h : Φ ∈ SB (α × β → k)) : rmL g Φ ∈ SB (α × β → k) :=
  ⟨h.1.comp_continuous (rm g).continuous, h.2.comp_homeomorph (rm g)⟩
end PositivityTheory.KCo
