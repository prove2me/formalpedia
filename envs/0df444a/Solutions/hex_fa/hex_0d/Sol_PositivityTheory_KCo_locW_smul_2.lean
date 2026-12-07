-- Prove2me | solution 2 for PositivityTheory.KCo.locW_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:35:54.118001+00:00
-- url     : https://prove2.me/submissions/4c3de459-8d8a-4210-9542-007b5567b1ae

import Definitions.hex_0b.hex_b9.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_KdExistsInv
import Definitions.hex_e8.hex_64.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_EqZeroOfLocW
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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
  {t : E →ₐ[F] Fv F v} {sec : Fv F v × Fv F v → AE F E} {α β κ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype κ] {JA : Matrix α α (AE F E)} {JB : Matrix β β (AE F E)} {ψ : AddChar (AF F) ℂ}
theorem solution (a : AF F) (w : (κ → AF F) × (κ → AF F)) : locW v (a • w) = evFin F v a • locW v w := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
