-- Prove2me | Theorems.hex_19.hex_bc.Thm_MainStatements_Tam_S_latHat_eq_hat
-- name    : MainStatements.Tam.S.latHat_eq_hat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:03:46.247599+00:00
-- url     : https://prove2.me/theorems/19bca986-12fd-50d1-8286-bf299fa83a37
-- title:
--   S: lat Hat eq hat
-- statement:
--   The S construction uses the lat Hat eq hat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/TubeMeasures/DisjointTubes/LevelStabilisers/MemStabOfLev.lean#L20-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/TubeMeasures/DisjointTubes/LevelStabilisers/MemStabOfLev.lean#L20-L34

import Definitions.hex_2d.hex_4f.Def_Development_WeilBound_RepresentationTheoryGL_TubeMeasures_DisjointTubes_TubeSt
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_0b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPrincipalLevelSubgroupOpen
import Definitions.hex_1b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LatHatOpenAndContinuous
import Definitions.hex_78.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteUnitaryPartIsInvertibleUnitaryAdelic
import Definitions.hex_e0.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryRepresentativesThetaCompatible
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_4b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeZeroOfIsVacO
import Definitions.hex_40.hex_85.Def_Development_WeilBound_RepresentationTheoryGL_TubeMeasures_DisjointTubes_LevelStabilisers_MemStabOfLev
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fa.hex_14.Thm_Formalism_L2_Ker_IntOff_hat
import Theorems.hex_a6.hex_0e.Thm_GlobalTheory_Member_Inhab_latHat_eq_hat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.StandardLattice Formalism.IndefR.Lev Formalism.IndefR.Datum GlobalTheory.AdelicScalar
open GlobalTheory.CovTop.VolUp
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open MainStatements MainStatements.Tam MainStatements.Tam.S

theorem MainStatements.Tam.S.latHat_eq_hat {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
    (L : Set (Fin n → E)) :
    (Formalism.MainNotions.StandardLattice.latHat F E L : Set (Fin n → RA F E)) = (GlobalTheory.AdLat.hat F L : Set (Fin n → RA F E)) := by sorry
