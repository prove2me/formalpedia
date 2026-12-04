-- Prove2me | solution 1 for GlobalTheory.HolDict.TransvGroup.closure_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:30:06.66856+00:00
-- url     : https://prove2.me/submissions/0d3d1c51-d9ca-4ad8-959b-dc6267a4ccb5

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_98.hex_75.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsArchimedeanAdeleChartOfRealChart
import Definitions.hex_d3.hex_05.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRealPointUnitaryWithComponents
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_0b.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicTransvectionSubgroupEqAdelesClosed
import Theorems.hex_7b.hex_67.Thm_GlobalTheory_HolDict_TransvGroup_anti_eq
import Theorems.hex_d0.hex_81.Thm_GlobalTheory_HolDict_TransvGroup_skew_of_mem
import Theorems.hex_e0.hex_52.Thm_GlobalTheory_HolDict_TransvGroup_tvHom_val
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.TransvGroup
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R] (σ : E →ₐ[F] E) {n : ℕ}
  {J N : Matrix (Fin n) (Fin n) E} {δ : E}
namespace GlobalTheory.HolDict.TransvGroup
theorem _root_.solution [CharZero F] (hN : N * N = 0) (hJ : Formalism.UG.cT (σ : E →+* E) N * J = J * N) (hδ : σ δ = -δ)
    (hsp : ∀ x : E, ∃ u v : F, x = u • (1 : E) + v • δ) (hd : J.det ≠ 0) {i j : Fin n} (hij : N i j ≠ 0) :
    Subgroup.closure {g : HR R σ J | ∃ a : R ⊗[F] E, g.1.1 - 1 = a • N.map (inclR (F := F) R)} =
      (tvHom R σ hN hJ hδ).range := by
  rw [← Subgroup.closure_eq (tvHom R σ hN hJ hδ).range]
  congr 1
  ext g
  constructor
  · rintro ⟨a, ha⟩
    rw [sub_eq_iff_eq_add'] at ha
    obtain ⟨s, rfl⟩ := anti_eq R σ hδ hsp a (skew_of_mem R σ hN hJ hd hij g a ha)
    exact ⟨Multiplicative.ofAdd s, Subtype.ext (Units.ext ha.symm)⟩
  · rintro ⟨s, rfl⟩
    exact ⟨_, by rw [tvHom_val, add_sub_cancel_left]⟩
end GlobalTheory.HolDict.TransvGroup
