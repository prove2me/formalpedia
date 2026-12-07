-- Prove2me | Theorems.hex_46.hex_28.Thm_PositivityTheory_ThKG_Loc_Cone_Vf_pres_of_hat
-- name    : PositivityTheory.ThKG.Loc.Cone.Vf.pres_of_hat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:36:57.460811+00:00
-- url     : https://prove2.me/theorems/46281566-d7dd-5399-bba6-cfc2ae0083bb
-- title:
--   Vf: pres of hat
-- statement:
--   The Vf construction uses the pres of hat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ConeShifts/PresOfHat.lean#L15-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ConeShifts/PresOfHat.lean#L15-L38

import Definitions.hex_5d.hex_cd.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_StarMemSchA
import Definitions.hex_f4.hex_e3.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ArchCone
import Definitions.hex_14.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryDoubledBlockDiagOne
import Definitions.hex_88.hex_e4.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_PresOfHat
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
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone PositivityTheory.ThKG.Loc.Cone.Vf
open scoped Matrix TensorProduct GlobalTheory.VacAny
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.LatVac
open PositivityTheory.ThK PositivityTheory.ThK.Vac PositivityTheory.ThKH.Iwas PositivityTheory.ThKH.Locrep
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ} {v : Pl F}

theorem PositivityTheory.ThKG.Loc.Cone.Vf.pres_of_hat {X : Spc F E n} {g : Matrix (Fin n) (Fin n) (AE F E)}
    (hg : ∀ z ∈ GlobalTheory.ThK.latHat X, g *ᵥ z ∈ GlobalTheory.ThK.latHat X) : g ∈ Pres v X := by sorry
