-- Prove2me | solution 1 for GlobalTheory.ThetaStalk.exists_nsmul_mem_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:16:43.85512+00:00
-- url     : https://prove2.me/submissions/dc6fd22a-c90d-427b-91c6-75a10719f0df

import Mathlib
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqTopOfTranslates
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_6f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceAnnihilatorRelativelyCompact
import Definitions.hex_7a.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImportsAlt
import Definitions.hex_0b.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaFunctionZeroOfInvariantFunctionals
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff ComplexOrder Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DefLift
noncomputable section
open GlobalTheory GlobalTheory.ThetaStalk
namespace GlobalTheory.ThetaStalk
theorem _root_.solution {G : Type} [NormedAddCommGroup G] [IsUltrametricDist G] [ProperSpace G]
    (U : AddSubgroup G) (hU : IsOpen (U : Set G)) (x : G) : ∃ N, 0 < N ∧ N • x ∈ U := by
  have : DiscreteTopology (G ⧸ U) := QuotientAddGroup.discreteTopology hU
  have hfin : ((QuotientAddGroup.mk : G → G ⧸ U) '' Metric.closedBall 0 ‖x‖).Finite :=
    ((isCompact_closedBall _ _).image QuotientAddGroup.continuous_mk).finite_of_discrete
  obtain ⟨a, b, hab, e⟩ := hfin.exists_lt_map_eq_of_forall_mem
    (f := fun n : ℕ => (QuotientAddGroup.mk (n • x) : G ⧸ U))
    (fun n => Set.mem_image_of_mem _ (mem_closedBall_zero_iff.2 (IsUltrametricDist.norm_nsmul_le x n)))
  refine ⟨b - a, Nat.sub_pos_of_lt hab, ?_⟩
  have := QuotientAddGroup.eq.1 e
  rwa [sub_nsmul _ hab.le, add_comm]
end GlobalTheory.ThetaStalk
