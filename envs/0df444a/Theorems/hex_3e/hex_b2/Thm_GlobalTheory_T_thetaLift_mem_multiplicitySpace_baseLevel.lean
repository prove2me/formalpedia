-- Prove2me | Theorems.hex_3e.hex_b2.Thm_GlobalTheory_T_thetaLift_mem_multiplicitySpace_baseLevel
-- name    : GlobalTheory.T.thetaLift_mem_multiplicitySpace_baseLevel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:22:33.0436+00:00
-- url     : https://prove2.me/theorems/3eb2f56d-89a2-526f-8d66-ab47051e10c1
-- title:
--   T: theta Lift mem multiplicity Space base Level
-- statement:
--   The T construction uses the theta Lift mem multiplicity Space base Level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftMemMultiplicitySpaceBaseLevelStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftMemMultiplicitySpaceBaseLevelStatement.lean#L7-L8

import Mathlib
import Definitions.hex_3f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftMemMultiplicitySpaceBaseLevel
import Definitions.hex_4d.hex_13.Def_Formalism_LocalToGlobal_IndefiniteReal_ThetaFireRow
import Definitions.hex_c7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftMemMultiplicitySpaceBaseLevelStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.thetaLift_mem_multiplicitySpace_baseLevel : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks), ∀ F : Face D A, R.toLevCh.Is A.μ0 → R.IsModels → R.IsThP → A.v0 = InfinitePlace.mk D.what₂.embLL → ∀ (b : Bool) (i : Fin D.R.m) (t : T) (y : (R.HV i t).H), R.extV i t y ∈ RecTie.levSubV (Vc D i) (R.cV i).W (levS _ (R.βV i) (RecTie.datVP R i t (R.levR F b))) (levChi _ (R.βV i) (RecTie.datVP R i t (R.levR F b))) → R.thF i t y ∈ Mult R.θ (R.MW i (sg0 D A)) (levS _ (R.βW i) (R.datWp i (R.levL F b (sg0 D A)))) (levChi _ (R.βW i) (R.datWp i (R.levL F b (sg0 D A)))) := by sorry
