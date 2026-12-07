-- Prove2me | solution 1 for PositivityTheory.ThKG.Std.col_el
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:59:45.473581+00:00
-- url     : https://prove2.me/submissions/8f079de6-f855-4d1d-9efd-b91393c1ec02

import Definitions.hex_2c.hex_7c.Def_Development_WeilBound_ThetaLifts_LocalTheory_StandardValuations_LocalSplittingLinearSkew
import Definitions.hex_19.hex_62.Def_Development_WeilBound_ThetaLifts_LocalTheory_UatClosure
import Definitions.hex_31.hex_3d.Def_Development_WeilBound_ThetaLifts_LocalTheory_StandardValuations_AdelicInclusionMapPlaceSection
import Theorems.hex_5d.hex_92.Thm_PositivityTheory_ThKG_Std_rk_c
import Theorems.hex_ef.hex_8e.Thm_PositivityTheory_ThKG_Std_vec_inc
import Theorems.hex_55.hex_c6.Thm_PositivityTheory_ThKG_Std_vmv
import Theorems.hex_43.hex_2f.Thm_PositivityTheory_ThKG_Std_sneg
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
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
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Std
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SplitFlip Matrix
open PositivityTheory.KCo PositivityTheory.ThK.SplitDict PositivityTheory.ThKG.StdDict PositivityTheory.ThKG.Loc MeasureTheory ValuativeRel Topology GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
  {t : E →ₐ[F] Fv F v} {sec : Fv F v × Fv F v → AE F E}

  {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁}
variable {b : GL (Fin n) (Fv F v)} {c : GL (Fin d) (Fv F v)} {b₁ : GL (Fin n₁) (Fv F v)} {c₁ : GL (Fin d₁) (Fv F v)}
namespace PositivityTheory.ThKG.Std
theorem _root_.solution (h : IsSec σ t sec) {x y j₀ j₁} (a : PX σ t W.J c x y j₀ j₁ (-1)) {p : Fin n → AE F E} {i s s'}
    (h1 : v1 t b p = Pi.single i s) (h2 : v2 σ t X.J b p = Pi.single i s') :
    cW t b c (vecMulVec p (incV F x)) = single i j₀ s ∧ cB σ t X W b c (vecMulVec p (incV F x)) = single i j₁ s' := by
  rw [(rk_c (σ := σ) (X := X) (W := W) _ _).1, (rk_c _ _).2, h1, h2, (vec_inc h a).1, (vec_inc h a).2.1, vmv, vmv, mul_one, mul_neg_one, sneg, neg_neg]
  exact ⟨rfl, rfl⟩
end PositivityTheory.ThKG.Std
