-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Cusp.Key.psi_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:09:22.499763+00:00
-- url     : https://prove2.me/submissions/1a7367e2-a5c9-4211-997e-f5df8e4f3507

import Definitions.hex_e0.hex_55.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ExistsCond
import Definitions.hex_87.hex_db.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_TowerCodimensionTwo
import Definitions.hex_05.hex_e0.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsBeta
import Definitions.hex_3b.hex_ac.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDict
import Definitions.hex_5f.hex_f0.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ActsOfReads
import Theorems.hex_0b.hex_bd.Thm_PositivityTheory_ThKEnd_Cusp_Key_sA_at
import Theorems.hex_cb.hex_ba.Thm_PositivityTheory_ThKEnd_Cusp_Key_sA_fst
import Theorems.hex_e4.hex_3c.Thm_PositivityTheory_ThKEnd_Cusp_Key_sA_snd
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_30.hex_1d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WeilTensorModels_At_kd_sub
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp PositivityTheory.ThKEnd.Cusp.Key
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.SplitFlip PositivityTheory.KCo
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d j : ℕ}
  {W : Spc F E d} {v : Pl F} {t : E →ₐ[F] Fv F v} {sec : Fv F v × Fv F v → AE F E}
variable (h : IsSec σ t sec)
include h
namespace PositivityTheory.ThKEnd.Cusp.Key
theorem _root_.solution {χ : AddChar (AE F E) ℂ} (hχ : IsChar σ χ) : χ.compAddMonoidHom (sA v sec) ≠ 1 := fun e => by
  obtain ⟨z, h1, h2, h3⟩ := hχ.2 v t
  have : z = sA v sec (piW t z) := sub_eq_zero.1 (h.ext _ (h1.kd_sub (sA_at _)) (by rw [map_sub, sA_fst h, sub_self])
    (by rw [map_sub, sA_snd h, h2, sub_self]))
  exact h3 (this ▸ DFunLike.congr_fun e (piW t z))
end PositivityTheory.ThKEnd.Cusp.Key
