-- Prove2me | Theorems.hex_2a.hex_7c.Thm_PositivityTheory_ThKG_Loc_Cone_Fin_comp_lat
-- name    : PositivityTheory.ThKG.Loc.Cone.Fin.comp_lat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:42:33.142926+00:00
-- url     : https://prove2.me/theorems/2a7c41c8-51a4-5237-ac6d-53b780a1a662
-- title:
--   Fin: comp lat
-- statement:
--   The Fin construction uses the comp lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ConeShifts/Plane.lean#L57-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ConeShifts/Plane.lean#L57-L82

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

theorem PositivityTheory.ThKG.Loc.Cone.Fin.comp_lat {p p' : Fin n → E} {q q' : Fin d → E}
    (hp : ∀ x ∈ X.L, ∃ s : E, s • p' ∈ X.L ∧ form σ X.J x p = s * form σ X.J p' p)
    (hq : ∀ y ∈ W.L, ∃ t : E, t • q' ∈ W.L ∧ form σ W.J y q = t * form σ W.J q' q) (v : Pl F) {γ} (hγ : γ ∈ latAtV X W v) :
    ∃ t : AE F E, t • rk F p' q' ∈ latAtV X W v ∧ hh σ X W γ (rk F p q) = t * hh σ X W (rk F p' q') (rk F p q) := by sorry
