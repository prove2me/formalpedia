-- Prove2me | solution 1 for GlobalTheory.HeisLaw.tCo_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:19:37.573067+00:00
-- url     : https://prove2.me/submissions/012c993f-468b-4316-a969-808db7de2928

import Mathlib
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_6c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NEqAndIsClosed
import Definitions.hex_51.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaUnipotentActionCocycle
import Theorems.hex_1f.hex_94.Thm_GlobalTheory_HeisLaw_lower_iA
import Theorems.hex_32.hex_b0.Thm_GlobalTheory_HeisLaw_hA_zero_swap
import Theorems.hex_b4.hex_12.Thm_GlobalTheory_HeisLaw_hA_span_iA
import Theorems.hex_03.hex_09.Thm_GlobalTheory_HeisLaw_hA_span_span
import Theorems.hex_71.hex_bf.Thm_GlobalTheory_HeisLaw_hA_span_fTop
import Theorems.hex_2a.hex_78.Thm_GlobalTheory_HeisLaw_hA_fTop_iA
import Theorems.hex_65.hex_9b.Thm_GlobalTheory_HeisLaw_hA_fTop_fTop
import Theorems.hex_db.hex_b2.Thm_GlobalTheory_HeisLaw_sum_mem_span
import Theorems.hex_dd.hex_38.Thm_GlobalTheory_HeisLaw_act_fTop
import Theorems.hex_f0.hex_92.Thm_GlobalTheory_HeisLaw_span_pred
import Theorems.hex_9b.hex_26.Thm_GlobalTheory_BesselCompare_hA_add
import Theorems.hex_52.hex_a8.Thm_GlobalTheory_RootExch_hA_add_right
import Theorems.hex_97.hex_d7.Thm_GlobalTheory_RootExch_hA_iA
import Theorems.hex_2e.hex_ae.Thm_GlobalTheory_RootExch_hA_mt
import Theorems.hex_17.hex_da.Thm_GlobalTheory_RootExch_hA_sub
import Theorems.hex_be.hex_19.Thm_GlobalTheory_RootExch_mulVec_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Per MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData (hA vecA actV)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeisLaw
open GlobalTheory.BesselCompare GlobalTheory.RootExch GlobalTheory.BesselClosed
variable {D : D7} {L A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
variable (d : FJDat L A B ι)
namespace GlobalTheory.HeisLaw
theorem _root_.solution {n n' : GA D B} (hn : n ∈ d.N) (hn' : n' ∈ d.N) :
    d.tCo (n * n') = d.tCo n + d.tCo n' - hA A (d.aCo n') (d.aCo n) := by
  obtain ⟨b, h⟩ := act_fTop d hn
  obtain ⟨b', h'⟩ := act_fTop d hn'
  have hs := lower_iA d hn (d.aCo n')
  have h1 := hA_span_fTop d (span_pred d hn (sum_mem_span d b'))
  rw [hA_sub, sub_eq_zero] at h1
  have h2 : d.tCo n' = hA B (∑ l, b' l • vecA B (d.e l)) (vecA B d.fTop) := by
    rw [FJDat.tCo, h', hA_add, hA_add, hA_fTop_fTop, hA_zero_swap (hA_fTop_iA d _), zero_add, zero_add]
  have h3 := hA_mt n (iA ι (d.aCo n')) (vecA B d.fTop)
  have h4 := hA_span_iA d hs (d.aCo n)
  have h5 := hA_span_span d hs (sum_mem_span d b)
  rw [hA_sub, sub_eq_zero] at h4 h5
  rw [hA_iA d.isom] at h4
  rw [hA_zero_swap (hA_span_iA d (sum_mem_span d b) _)] at h5
  unfold actV at h
  rw [h, hA_add_right, hA_add_right, h4, h5, hA_zero_swap (hA_fTop_iA d _)] at h3
  have h6 : d.tCo (n * n') = d.tCo n + hA B ((mt B n).mulVec (iA ι (d.aCo n'))) (vecA B d.fTop) + d.tCo n' := by
    unfold actV at h'
    rw [h2, ← h1, FJDat.tCo, FJDat.tCo, actV, actV, mulVec_mul, h', Matrix.mulVec_add, Matrix.mulVec_add, hA_add, hA_add]
  linear_combination h6 + h3
end GlobalTheory.HeisLaw
