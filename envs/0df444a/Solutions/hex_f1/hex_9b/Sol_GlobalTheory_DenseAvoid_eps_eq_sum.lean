-- Prove2me | solution 1 for GlobalTheory.DenseAvoid.eps_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T03:24:44.183975+00:00
-- url     : https://prove2.me/submissions/21df3bc1-5cdc-4f41-999b-c0615af731b7

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_e8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialOfLocal
import Definitions.hex_ef.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCoordField
import Definitions.hex_d0.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalPointPolynomialIdempotentUnitValue
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_cb.hex_63.Thm_GlobalTheory_LocalGlobalChar_ev_ind
import Theorems.hex_e6.hex_03.Thm_GlobalTheory_LocalGlobalChar_fin_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct
open Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.DenseAvoid
open GlobalTheory.LocalGlobalChar
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.DenseAvoid
theorem _root_.solution (S : Finset (HeightOneSpectrum (𝓞 F))) :
    eps S = pairA F 1 0 + ∑ v ∈ S, pairA F 0 (ind {v}) := by
  classical
  have hext : ∀ a b : AF F, fstA F a = fstA F b → sndA F a = sndA F b → a = b := fun a b h1 h2 => Prod.ext h1 h2
  refine hext _ _ ?_ (fin_ext fun u => ?_)
  · rw [map_add, map_sum]
    change (1 : Ainf F) = 1 + ∑ v ∈ S, (0 : Ainf F)
    rw [Finset.sum_const_zero, add_zero]
  · rw [map_add, map_sum, map_add, map_sum]
    change evalV F u (ind S) = evalV F u 0 + ∑ v ∈ S, evalV F u (ind {v})
    simp_rw [ev_ind, Finset.mem_singleton, map_zero, zero_add]
    rw [Finset.sum_ite_eq]
end GlobalTheory.DenseAvoid
