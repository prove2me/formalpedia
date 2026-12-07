-- Prove2me | solution 1 for GlobalTheory.QuantumMinorCharts.commute_cap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:11:14.37956+00:00
-- url     : https://prove2.me/submissions/cb7c3962-39e1-4d15-bf91-1ada5ca30812

import Mathlib
import Definitions.hex_27.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CoreFinite
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_b9.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommuteOfMemZalg
import Theorems.hex_e7.hex_60.Thm_GlobalTheory_QuantumMinorCharts_commute_gen_qdet
import Theorems.hex_66.hex_7c.Thm_GlobalTheory_QuantumMinorCharts_commute_qdet_of_gen
import Theorems.hex_3e.hex_e9.Thm_GlobalTheory_QuantumMinorCharts_glRel_Eop
import Theorems.hex_cb.hex_8a.Thm_GlobalTheory_QuantumMinorCharts_commute_Eop
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_CuspRep_glRel_Eop


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.QuantumMinorCharts
open Equiv Formalism.REAL
open GlobalTheory.CuspRep NumberField
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.QuantumMinorCharts
theorem _root_.solution (τ τ' : E →+* ℂ) (u v : ℂ) : Commute (cap (a := a) τ u) (cap τ' v) := by
  unfold cap
  refine commute_qdet_of_gen (fun i j => ?_) _
  by_cases h : τ = τ'
  · subst h
    exact commute_gen_qdet (glRel_Eop τ) _ i j
  · exact (commute_qdet_of_gen (fun k l => (commute_Eop h i j k l).symm) _).symm
end GlobalTheory.QuantumMinorCharts
