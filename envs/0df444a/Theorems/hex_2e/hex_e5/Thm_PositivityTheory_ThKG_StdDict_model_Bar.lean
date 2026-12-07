-- Prove2me | Theorems.hex_2e.hex_e5.Thm_PositivityTheory_ThKG_StdDict_model_Bar
-- name    : PositivityTheory.ThKG.StdDict.model_Bar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:04:57.170577+00:00
-- url     : https://prove2.me/theorems/2ee54d69-bf7c-51d8-9993-e029153f616f
-- title:
--   Std Dict: model Bar
-- statement:
--   The Std Dict construction uses the model Bar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/StandardValuations/VacuumImageIntertwiner.lean#L422-L439
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/StandardValuations/VacuumImageIntertwiner.lean#L422-L439

import Definitions.hex_e2.hex_42.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitDict
import Definitions.hex_52.hex_52.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_LocalDef
import Definitions.hex_1d.hex_41.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_VaceigenDual
import Definitions.hex_df.hex_4b.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_LmOfLinBar
import Definitions.hex_ec.hex_d0.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictAd
import Definitions.hex_62.hex_3e.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictMod
import Definitions.hex_7b.hex_36.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictSec
import Definitions.hex_82.hex_1b.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfActs
import Definitions.hex_52.hex_fd.Def_Development_WeilBound_ThetaLifts_LocalTheory_StandardValuations_VacuumImageIntertwiner
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.StdDict
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SplitFlip Matrix
open PositivityTheory.KCo PositivityTheory.ThK PositivityTheory.ThK.SplitDict
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
  {t : E →ₐ[F] Fv F v} {sec : Fv F v × Fv F v → AE F E} {n d : ℕ} {X : Spc F E n} {W : Spc F E d} {M : Model σ X W}
  {ψ : AddChar (AF F) ℂ}
variable {b : GL (Fin n) (Fv F v)} {c : GL (Fin d) (Fv F v)}

theorem PositivityTheory.ThKG.StdDict.model_Bar {B : Base F E} (hB : B.IsGood σ) {r s r' s' : ℕ} (hX : X.IsHerm σ B r s) (hW : W.IsSkew σ B r' s')
    (hφ : M.IsVac B.ψ v (M.vac v)) {χX χW : Chr F E} {om : Rep σ X W} (hom : M.IsWeil B.ψ χX χW om)
    (hb : IsSplitBasis t X.L b) (hc : IsSplitBasis t W.L c) {δ : Fv F v}
    (hδ : ∀ x : Fv F v, (∀ y ∈ v.adicCompletionIntegers F, psiLoc B.ψ v (x * y) = 1) ↔ δ * x ∈ v.adicCompletionIntegers F)
    {b' : GL (Fin n) (Fv F v)} (hb' : b'.1 = δ • b.1) : ∃ ι, M.IsLinBar B.ψ t b' c ι ∧ ι (M.vac v) = intInd v ∧
      (∀ g ∈ UAt σ X (evFin F v), Reads v ι (om (g, 1)) (omB (chrW χW t) (chrW χX t) (inB t b' g) 1)) ∧
      ∀ h ∈ UAt σ W (evFin F v), Reads v ι (om (1, h)) (omB (chrW χW t) (chrW χX t) 1 (inB t c h)) := by sorry
