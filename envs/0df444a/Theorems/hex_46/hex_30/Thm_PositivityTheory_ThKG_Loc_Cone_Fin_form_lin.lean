-- Prove2me | Theorems.hex_46.hex_30.Thm_PositivityTheory_ThKG_Loc_Cone_Fin_form_lin
-- name    : PositivityTheory.ThKG.Loc.Cone.Fin.form_lin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:22:12.845698+00:00
-- url     : https://prove2.me/theorems/46302f82-0abf-54fe-9ec3-13b56351625b
-- title:
--   Fin: form lin
-- statement:
--   The Fin construction uses the form lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ConeShifts/Plane.lean#L84-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ConeShifts/Plane.lean#L84-L86

import Definitions.hex_55.hex_7f.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_PureCancel
import Definitions.hex_0e.hex_55.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_Plane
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
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone PositivityTheory.ThKG.Loc.Cone.Fin
open scoped TensorProduct NNReal Matrix nonZeroDivisors GlobalTheory.VacAny Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.LatVac
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d n₁ d₁ : ℕ}
variable {X : Spc F E n} {W : Spc F E d}

theorem PositivityTheory.ThKG.Loc.Cone.Fin.form_lin (J : Matrix (Fin n) (Fin n) E) (s t : E) (x u y z : Fin n → E) :
    form σ J (s • x + u + t • y) z = s * form σ J x z + form σ J u z + t * form σ J y z := by sorry
