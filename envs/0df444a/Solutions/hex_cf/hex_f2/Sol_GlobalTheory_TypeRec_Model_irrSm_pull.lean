-- Prove2me | solution 1 for GlobalTheory.TypeRec.Model.irrSm_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:08:41.398644+00:00
-- url     : https://prove2.me/submissions/a03294fa-c2d4-4a0d-be89-4094457e4428

import Mathlib
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_58.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepthZeroLabelsOfLabelLaws
import Definitions.hex_5d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitExEveryDatum
import Definitions.hex_e0.hex_ad.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtA
import Definitions.hex_c1.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CompletionExistence_LeOneIffOfMulEqOne
import Definitions.hex_24.hex_89.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsSplitPlace
import Theorems.hex_3c.hex_a0.Thm_GlobalTheory_TypeRec_Model_map_surj
import Theorems.hex_eb.hex_cf.Thm_GlobalTheory_GLp_Model_isIrrRep_iff
import Theorems.hex_d5.hex_4c.Thm_GlobalTheory_GLp_Supp_InInd_irr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.TypeRec GlobalTheory.TypeRec.Model
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.TypeRec.factG
namespace GlobalTheory.TypeRec.Model
theorem _root_.solution {D : D7} (I : Ident D) (k v) {n : ℕ} (σ) : GlobalTheory.SerSys.IrrSm (pull I k v (n := n) σ) := by
  refine ⟨(GlobalTheory.GLp.Model.isIrrRep_iff _).2 (GlobalTheory.CuspRep.ParLaws.isIrreducible_comp σ.irr _ (map_surj I k v n)), fun x => ?_⟩
  have hc : Continuous (Matrix.GeneralLinearGroup.map (n := Fin n) (I.i k v).toRingHom) :=
    Units.continuous_iff.2 ⟨continuous_matrix fun a b => (I.cont k v).comp (Units.continuous_val.matrix_elem a b),
      continuous_matrix fun a b => (I.cont k v).comp (Units.continuous_coe_inv.matrix_elem a b)⟩
  exact (σ.smooth x).preimage hc
end GlobalTheory.TypeRec.Model
