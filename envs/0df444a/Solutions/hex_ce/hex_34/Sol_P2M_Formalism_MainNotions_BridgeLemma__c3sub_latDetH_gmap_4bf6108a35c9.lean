-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__c3sub_latDetH_gmap_4bf6108a35c9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:04:30.752964+00:00
-- url     : https://prove2.me/submissions/03a2c624-709e-4d5d-8e7a-1138b258d175

import Definitions.hex_ef.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_PrimitiveMeanOverWords
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_3c.hex_e5.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_IdxRules
import Definitions.hex_3a.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenusMassPosOfMassLowerBound
import Theorems.hex_03.hex_ec.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3sub_dual_gmap_26cec8bbfb30
import Theorems.hex_29.hex_f9.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3sub_span_gmap_bc9d569c1b48
import Theorems.hex_39.hex_63.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3sub_gmap_inf_058b807f94b5
import Theorems.hex_c9.hex_b2.Thm_Formalism_EigenvalueLevelCeiling_idxRules_lidx_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Type} [Field K] [NumberField K] [StarRing K] {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V]
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (h : V →ₗ⋆[K] V →ₗ[K] K) (γ : V ≃ₗ[K] V) (hγ : γ ∈ Formalism.HermitianLatticesTheory.isom h)
    (M : Submodule (𝓞 K) V) : latDetH h (Formalism.HermitianLatticesTheory.gmap γ M) = latDetH h M := by
  have h1 : dualInH h (Formalism.HermitianLatticesTheory.gmap γ M) = Formalism.HermitianLatticesTheory.gmap γ (dualInH h M) := by
    unfold dualInH
    rw [c3sub_dual_gmap h γ hγ, c3sub_span_gmap, c3sub_gmap_inf]
  unfold latDetH genIdxH
  rw [h1]
  congr 1
  refine finprod_congr fun P => ?_
  have := P.isPrime
  congr 1
  unfold Formalism.HermitianLatticesTheory.gmap
  exact Formalism.EigenvalueLevelCeiling.idxRules_lidx_map P.asIdeal (γ : V →ₗ[K] V) γ.injective _ _
end Formalism.MainNotions.BridgeLemma₂
