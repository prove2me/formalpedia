-- Prove2me | solution 1 for GlobalTheory.XCharComb.tmul_one_mem_finId
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:52:31.688048+00:00
-- url     : https://prove2.me/submissions/ef1f6942-03ee-4192-86a3-e8c7e8129f17

import Mathlib
import Definitions.hex_d5.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TmulMemComplId
import Definitions.hex_0e.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentSumInfPartIntegralOneSubMem
import Definitions.hex_47.hex_db.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsValuationOneElementAtGridPlaces
import Definitions.hex_d2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentSumAuxiliaryPlaces
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DependenceFixed
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Definitions.hex_58.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ComplementaryIdealMembershipCriterion
import Theorems.hex_7b.hex_30.Thm_GlobalTheory_XCharComb_one_mem_intAf
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_0b.hex_b4.Thm_GlobalTheory_LatLocBasis_one_mem_intAf
import Theorems.hex_69.hex_47.Thm_GlobalTheory_LatVac_one_mem_intAf
import Theorems.hex_5a.hex_d2.Thm_GlobalTheory_SplitHeckeLabel_one_mem_intAf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory.XCharBF
noncomputable section
open GlobalTheory GlobalTheory.XCharComb
variable {D : D7}
namespace GlobalTheory.XCharComb
theorem _root_.solution {𝔠 : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E} {a : D.host.E} (ha : a ∈ 𝔠) :
    a ⊗ₜ[D.host.F] (1 : Formalism.L2.Herm.Af D.host.F) ∈ finId 𝔠 :=
  ⟨_, tmul_mem_complId one_mem_intAf ha, rfl⟩
end GlobalTheory.XCharComb
