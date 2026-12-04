-- Prove2me | solution 1 for GlobalTheory.DefiniteBC.host_unramified
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:33:00.652261+00:00
-- url     : https://prove2.me/submissions/51c71634-b820-4f19-836c-d06ab730f1f4

import Mathlib
import Definitions.hex_04.hex_30.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnramBridgeHolds
import Definitions.hex_3c.hex_7a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseChangeDistinctness
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_89.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOfNodupSumMultisetOfEq
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_27.hex_18.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualIsoDetGenMNeZero
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_1e.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitAtOfIsSplitPl
import Theorems.hex_ca.hex_99.Thm_Formalism_L2_Pj_unramBridge_holds
import Theorems.hex_88.hex_a6.Thm_GlobalTheory_Mem_host_cmData


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.BasicNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.DefiniteBC
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂}
attribute [local instance] host_isCMField
variable {A : NAut N}
namespace GlobalTheory.DefiniteBC
theorem _root_.solution (H : Host R) (w : PlE H) :
    Algebra.IsUnramifiedAt (𝓞 (maximalRealSubfield H.E)) w.asIdeal := by
  have h : Algebra.Unramified (𝓞 (maximalRealSubfield H.E)) (𝓞 H.E) :=
    Formalism.L2.Pj.unramBridge_holds H.E fun P hP => by
      letI := H.cmStar
      obtain ⟨θ, t, e1, e2⟩ := (GlobalTheory.Mem.host_cmData R H).cmUnram.2.2 P hP
      refine ⟨θ, ?_⟩
      have : RingOfIntegers.mapRingEquiv (IsCMField.complexConj H.E : H.E ≃+* H.E) θ = t :=
        RingOfIntegers.ext e1.symm
      rwa [this]
  exact Algebra.unramified_iff_forall.1 h ⟨w.asIdeal, w.isPrime⟩
end GlobalTheory.DefiniteBC
