-- Prove2me | solution 1 for Formalism.MainNotions.PGAL.mapS_ptS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:40:21.001054+00:00
-- url     : https://prove2.me/submissions/836243dd-6678-4a23-8180-d8da1a89f7fe

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_bc.hex_87.Def_Formalism_LocalRingCardinality_DataRRMetric
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_14.hex_c9.Def_Formalism_SharpRestriction_Divisibility_GoodPartEigenspaceKernelSplitting
import Theorems.hex_16.hex_dd.Thm_Formalism_MainNotions_PGAL_frS_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PGAL
open Formalism.BasicNotions NumberField
attribute [instance] CjDat.iMt CjDat.iMti CjDat.iMtf CjDat.iMj CjDat.iMji CjDat.iMjf
variable {K : Type} [Field K] [NumberField K] [StarRing K]
namespace Formalism.MainNotions.PGAL
theorem _root_.solution (A B : HLat K) (hA : ∀ v, IsUnit (A.X v).det) (s : K →+* ℂ) (φ : A.V →ₗ[K] B.V) (x : A.V) :
    mapS A B s φ (ptS A s x) = ptS B s (φ x) := by
  unfold mapS ptS
  have h1 : Matrix.mulVec ((LinearMap.toMatrix A.b B.b φ).map s) (fun i => s (A.b.repr x i)) =
      fun i => s (B.b.repr (φ x) i) := by
    funext i
    have := RingHom.map_mulVec s (LinearMap.toMatrix A.b B.b φ) (fun i => A.b.repr x i) i
    rw [LinearMap.toMatrix_mulVec_repr] at this
    exact this.symm
  have h2 : (frS A s) * (frS A s)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (frS_det A hA s)
  rw [Matrix.toLpLin_apply]
  congr 1
  show Matrix.mulVec _ (Matrix.mulVec (frS A s)⁻¹ _) = _
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, h2, Matrix.mul_one, ← Matrix.mulVec_mulVec, h1]
end Formalism.MainNotions.PGAL
