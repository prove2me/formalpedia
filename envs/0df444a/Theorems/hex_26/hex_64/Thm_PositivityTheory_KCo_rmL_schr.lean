-- Prove2me | Theorems.hex_26.hex_64.Thm_PositivityTheory_KCo_rmL_schr
-- name    : PositivityTheory.KCo.rmL_schr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:02:04.152132+00:00
-- url     : https://prove2.me/theorems/266471ca-830c-5027-8fb0-e4e688e2ab5a
-- title:
--   KCo: rm L schr
-- statement:
--   The KCo construction uses the rm L schr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/KdExistsInv.lean#L70-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/KdExistsInv.lean#L70-L83

import Definitions.hex_66.hex_42.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_KdMulRight
import Definitions.hex_db.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ExistsEqMulApplyZero
import Definitions.hex_0b.hex_b9.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_KdExistsInv
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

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

theorem PositivityTheory.KCo.rmL_schr [Invertible (2 : k)] (ψ : AddChar k ℂ) (g : GL β k) (w) (Φ : (α × β → k) → ℂ) :
    rmL g (schr ψ w Φ) = schr ψ (ofM (toM w.1 * (g⁻¹).1), ofM (toM w.2 * (g.1)ᵀ)) (rmL g Φ) := by sorry
