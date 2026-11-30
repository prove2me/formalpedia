-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.ordDet_eq_zero_of_mem_integralGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:18:47.644543+00:00
-- url     : https://prove2.me/submissions/940acdb1-0ff7-475b-ac26-024017e8f8f8

import Mathlib
import Definitions.hex_35.hex_e9.Def_GroundTheory_AutomorphicForms_GL2_GJParabolicFubini
import Definitions.hex_54.hex_e0.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZeta
import Definitions.hex_9f.hex_93.Def_GroundTheory_AutomorphicForms_HaarCosets
import Definitions.hex_9f.hex_9f.Def_GroundTheory_AutomorphicForms_GL2_GJInducedZeta
import Theorems.hex_44.hex_26.Thm_GroundTheory_LocalField_ord_unit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa Measures MeasureTheory Polynomial ValuativeRel Topology
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution {y : GL (Fin n) F} (hy : y ∈ integralGL F n) : ordDet y = 0 := by
  obtain ⟨u, rfl⟩ := hy
  have : ((integralGLHom F n u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).det =
      (((Matrix.GeneralLinearGroup.det u : (𝒪[F])ˣ) : 𝒪[F]) : F) := by
    show ((RingHom.mapMatrix (𝒪[F]).subtype) (u : Matrix (Fin n) (Fin n) 𝒪[F])).det = _
    rw [← RingHom.map_det]
    rfl
  rw [ordDet, this]
  exact LocalField.ord_unit _
end GroundTheory.Automorphic.GodementJacquet
