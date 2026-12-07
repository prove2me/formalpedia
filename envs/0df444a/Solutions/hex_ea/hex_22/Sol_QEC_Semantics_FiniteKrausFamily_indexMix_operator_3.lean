-- Prove2me | solution 3 for QEC.Semantics.FiniteKrausFamily.indexMix_operator
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:15:49.206304+00:00
-- url     : https://prove2.me/submissions/ea7c5a13-fc27-4d02-9146-dd31ad836b09

import Definitions.hex_f9.hex_e0.Def_QEC_Semantics_Channels_KrausKnillLaflamme
import Definitions.hex_40.hex_45.Def_QEC_Semantics_Channels_ChoiKraus
import Definitions.hex_8d.hex_6e.Def_QEC_Semantics_ErrorCorrection_KLRecovery
set_option autoImplicit false
universe u v w
open QEC
open QEC.Semantics
open scoped BigOperators ComplexOrder
noncomputable section
open QEC.Semantics.FiniteKrausFamily
variable {ι : Type v} [Fintype ι]
variable {κ : Type w} [Fintype κ]
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace Complex H]
    [FiniteQuantumSystem H]
variable [DecidableEq ι]
omit [DecidableEq ι]
theorem solution (E : FiniteKrausFamily ι H H)
    (U : Matrix ι ι Complex) (a : ι) :
    (E.indexMix U).operator a = ∑ i : ι, U i a • E.operator i := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
