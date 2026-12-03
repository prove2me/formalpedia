-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.algebraMap_smul_fixedVectors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:35:37.18954+00:00
-- url     : https://prove2.me/submissions/06cfce1b-1cea-40dc-a48e-3a2bac61676c

import Mathlib
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Definitions.hex_69.hex_22.Def_GroundTheory_AutomorphicForms_Spherical
import Definitions.hex_d1.hex_9b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideLast
import Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
import Theorems.hex_ab.hex_04.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_integralGL
import Theorems.hex_a7.hex_36.Thm_GroundTheory_Automorphic_HeckeAlgebra_HeckeAlgebraLevel_coe_smul_fixedVectors


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
universe u
open GroundTheory GroundTheory.Automorphic
open MeasureTheory GLnLocal Iwasawa HeckeAlgebra HeckeAlgebraLevel AddMonoidAlgebra
open GroundTheory.Automorphic.Spherical
variable {n : ℕ}
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin n) F) V} (c : ℂ) (v : fixedVectors ρ (integralGL F n)) :
    (algebraMap ℂ (SphericalHecke μ (F := F) (n := n)) c) • v = c • v := by
  have hKc := isCompact_integralGL F n
  have hKo := isOpen_integralGL F n
  refine Subtype.ext ?_
  rw [coe_smul_fixedVectors, Algebra.algebraMap_eq_smul_one, val_smul, val_one,
    HeckeAlgebra.coe_smul, heckeAct_smul_left _ (idem μ hKc hKo).mem
      (smooth_of_mem_fixedVectors hKo v.2), heckeAct_idem_of_mem hKc hKo v.2]
  rfl
end GroundTheory.Automorphic.Spherical
