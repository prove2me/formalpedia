-- Prove2me | Theorems.hex_30.hex_2f.Thm_P2M_GlobalTheory_FinPl_OrbitCoset_inK_mul__0f081fedaf9a
-- name    : P2M_GlobalTheory_FinPl_OrbitCoset_inK_mul__0f081fedaf9a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:13:59.175512+00:00
-- url     : https://prove2.me/theorems/302f2298-755f-5142-a021-eedbdf2b7d37
-- title:
--   P2 M Global Theory Fin Pl Orbit Coset in K mul  0f081fedaf9a: P2 M Global Theory Fin Pl Orbit Coset in K mul  0f081fedaf9a
-- statement:
--   The P2 M Global Theory Fin Pl Orbit Coset in K mul  0f081fedaf9a construction uses the P2 M Global Theory Fin Pl Orbit Coset in K mul  0f081fedaf9a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BesselUnfoldingOrbitMemParabolicMulStabiliser.lean#L55-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BesselUnfoldingOrbitMemParabolicMulStabiliser.lean#L55-L61

import Mathlib
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValueDoubleExact
import Definitions.hex_5f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatrixMulVecMemAdeleIdealSupportedOnPlaces
import Definitions.hex_74.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselUnfoldingOrbitMemParabolicMulStabiliser
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter (compFin ExtUnramAt CharUnramAt)
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastKer lastPair)
open GlobalTheory.FinPl
noncomputable section
set_option synthInstance.maxHeartbeats 200000
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.OrbitCoset
variable {D : D7}

theorem P2M_GlobalTheory_FinPl_OrbitCoset_inK_mul__0f081fedaf9a {S : HSp D} {L : Lat S} {P : Pl D → Prop} {a b : GA D S} (ha : InK S L P a) (hb : InK S L P b) :
    InK S L P (a * b) := by sorry

alias «GlobalTheory».«FinPl».«OrbitCoset».«inK_mul'» := P2M_GlobalTheory_FinPl_OrbitCoset_inK_mul__0f081fedaf9a
