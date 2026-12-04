-- Prove2me | solution 1 for GlobalTheory.Mem.R3.DTheta.hLev_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:27:41.380183+00:00
-- url     : https://prove2.me/submissions/3308d743-d9af-4274-b98a-eb6d5ed9a29b

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_dc.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodProjectorSmallestSpaceForms
import Theorems.hex_70.hex_b7.Thm_GlobalTheory_Mem_R3_DTheta_cc_eq
import Theorems.hex_41.hex_2c.Thm_GlobalTheory_Mem_R3_DTheta_ccp_eq
import Theorems.hex_7d.hex_82.Thm_GlobalTheory_Mem_R3_DTheta_ioC_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.DTheta
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace GlobalTheory.Mem.R3.DTheta
theorem _root_.solution (R : RealDat D A Ks) (F : Face D A) (tupT : D.what₂.Tup → T) (hm : 0 < D.R.m) (hTop : TopMultH R)
    (hS : StepLev R F) (b : Bool) (μ : D.what₂.Tup) :
    ∀ k (_ : k + 1 ≤ D.R.m - 1) (y : (toChainReal R F tupT hm hTop).CC b μ (k + 1)),
      (y : (toChainReal R F tupT hm hTop).Amb (k + 1)) ∈ (toChainReal R F tupT hm hTop).CCP b μ (k + 1) →
      (((toChainReal R F tupT hm hTop).ioC b μ k y : (toChainReal R F tupT hm hTop).CC b μ k) :
        (toChainReal R F tupT hm hTop).Amb k) ∈ (toChainReal R F tupT hm hTop).CCP b μ k := by
  intro k hk y hy
  have hy' : y.1 ∈ R.CC (tupT μ) (k + 1) := by
    rw [← cc_eq R F tupT hm hTop b μ (k + 1) (by omega)]; exact y.2
  rw [ccp_eq R F tupT hm hTop b μ (k + 1) (by omega)] at hy
  rw [ccp_eq R F tupT hm hTop b μ k (by omega), ioC_val R F tupT hm hTop b μ k (by omega) y hy']
  exact hS b (tupT μ) k (by omega) ⟨y.1, hy'⟩ hy
end GlobalTheory.Mem.R3.DTheta
