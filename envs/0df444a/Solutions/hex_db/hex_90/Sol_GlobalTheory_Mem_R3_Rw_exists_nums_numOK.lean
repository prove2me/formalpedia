-- Prove2me | solution 1 for GlobalTheory.Mem.R3.Rw.exists_nums_numOK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T22:46:41.811487+00:00
-- url     : https://prove2.me/submissions/9744ae60-dd64-4740-ace5-c9508f025415

import Definitions.hex_16.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowsRestWordColumnUnitBaseTupleAlt
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_de.hex_f4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowE
import Definitions.hex_e3.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_Imports
import Definitions.hex_4b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodFactorisationScalarReferenceTupleEqOne
import Theorems.hex_90.hex_92.Thm_GlobalTheory_Mem_R3_Rw_NumDef_ijIdx_eq_can
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_Mem_R3_Rw_NumDef_zeOf_eq
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw
open NumDef
namespace GlobalTheory.Mem.R3.Rw
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 8000000 in
theorem _root_.solution : ∀ (B : Base) (C : Cols B) (G : Type) [Group G] (p : PkB B C G) (e : PerD p) (W₀ : RowsRest B C),
    ∃ n : Nums p W₀, ∀ η hη V S N G', NumOK (assemble B C (p.what₂ e W₀ n η hη) V S N G') := by
  intro B C G _ p e W₀
  refine ⟨numsOf p e W₀, fun η hη V S N G' => ?_⟩
  exact
  { lam := fun μ j _ _ π _ => rfl
    bu := fun u φ x => by
      dsimp only [assemble, Pk.what₂, RowsRest.what₂, numsOf, data0, buSec, Rows.Data.sec, Rows.Data.iotaQ, Rows.Data.Qsp, Rows.Data.Usp, Rows.Data.V0, Rows.Data.iota]
      delta Rows.Data.downTo
      with_unfolding_all rfl
    ze := fun u μ c h1 h2 h3 => by
      with_unfolding_all
        refine zeOf_eq (data0 p e W₀) u μ c ⟨?_, ?_⟩ ?_
        · intro φ F hF
          have h := h1 φ F hF
          dsimp only [assemble, Pk.what₂, RowsRest.what₂, numsOf, data0, buSec, Rows.Data.sec, Rows.Data.iotaQ, Rows.Data.Qsp, Rows.Data.Usp, Rows.Data.V0, Rows.Data.iota] at h ⊢
          delta Rows.Data.downTo at h ⊢
          exact h
        · obtain ⟨φ, F, hF, hn⟩ := h2
          exact ⟨φ, F, hF, hn⟩
        · obtain ⟨z, hz⟩ := h3
          exact ⟨z, hz⟩
    idx := fun Y => ⟨fun μ j w h1 h2 => (ijIdx_eq_can _ Y μ j h1 h2 w).symm, fun μ j w _ _ => rfl⟩
    jw := fun μ j w _ _ => rfl }
end GlobalTheory.Mem.R3.Rw
