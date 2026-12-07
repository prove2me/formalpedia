-- Prove2me | Theorems.hex_37.hex_ff.Thm_PositivityTheory_ThKG_Loc_FL_rv_add
-- name    : PositivityTheory.ThKG.Loc.FL.rv_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:37:17.163185+00:00
-- url     : https://prove2.me/theorems/37ff77e8-04ac-5632-b632-0a803042150d
-- title:
--   FL: rv add
-- statement:
--   The FL construction uses the rv add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/UnramifiedCohomology/SpanSoLoc.lean#L157-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/UnramifiedCohomology/SpanSoLoc.lean#L157-L174

import Definitions.hex_1e.hex_05.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_KAtCompact
import Definitions.hex_96.hex_0c.Def_Development_WeilBound_ThetaLifts_LocalTheory_AdmissiblePureTensorSchwartz
import Definitions.hex_db.hex_81.Def_Development_WeilBound_ThetaLifts_SmallCones_MatCancel
import Definitions.hex_71.hex_df.Def_Development_WeilBound_ThetaLifts_SmallCones_SoDefs
import Definitions.hex_e1.hex_11.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_FullOfSoLoc
import Definitions.hex_99.hex_d0.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_SpanSoLoc
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.FL
open scoped TensorProduct NNReal Matrix nonZeroDivisors GlobalTheory.VacAny Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.LatVac PositivityTheory.ThKG.Loc.Cone PositivityTheory.ThKG.Loc.Cone.Fin PositivityTheory.ThKCT
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d n₁ d₁ : ℕ}
  {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁}
attribute [local instance] PositivityTheory.ThK.kc_ring PositivityTheory.ThK.adele_t2Space PositivityTheory.ThK.kc_smul

theorem PositivityTheory.ThKG.Loc.FL.rv_add (B : Base F E) (M : Model σ X W) (v : Pl F) {x : Fin d → E} (hx : form σ W.J x x = 0) (p q : Fin n → AE F E)
    (φ : Fl F v n d) : rv B M v (Matrix.vecMulVec (p + q) (incV F x)) φ =
      rv B M v (Matrix.vecMulVec p (incV F x)) (rv B M v (Matrix.vecMulVec q (incV F x)) φ) := by sorry
