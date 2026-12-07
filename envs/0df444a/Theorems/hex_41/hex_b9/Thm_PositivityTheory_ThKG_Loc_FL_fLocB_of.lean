-- Prove2me | Theorems.hex_41.hex_b9.Thm_PositivityTheory_ThKG_Loc_FL_fLocB_of
-- name    : PositivityTheory.ThKG.Loc.FL.fLocB_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:42:30.195523+00:00
-- url     : https://prove2.me/theorems/41b99d92-99d7-5f55-956c-9d1e658ebb7c
-- title:
--   FL: f Loc B of
-- statement:
--   The FL construction uses the f Loc B of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/UnramifiedCohomology/FLocBOf.lean#L84-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/UnramifiedCohomology/FLocBOf.lean#L84-L228

import Definitions.hex_99.hex_d0.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_SpanSoLoc
import Definitions.hex_0e.hex_4b.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_KAtCompact
import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_56.hex_7a.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_FLocBOf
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
variable {B : Base F E} {M : Model σ X W} {M₁ : Model σ X₁ W₁} {H : Plane E n n₁} {H' : Plane E d d₁} {v : Pl F}

theorem PositivityTheory.ThKG.Loc.FL.fLocB_of (hI : IdeleFub) (hJ : IdealId0) (hS : StabEx) (hIw : IwaEx) (hMx : MixAB) (hT : PositivityTheory.ThKEst.TriplePair)
    (hSt : SoStab) (hSe : SoEv) (hLi : LinEx) : FLocB := by sorry
