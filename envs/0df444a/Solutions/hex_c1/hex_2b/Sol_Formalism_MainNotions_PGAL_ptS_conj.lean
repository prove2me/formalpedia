-- Prove2me | solution 1 for Formalism.MainNotions.PGAL.ptS_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:22:28.808056+00:00
-- url     : https://prove2.me/submissions/a727a68e-8a4d-481f-bebd-bc75af9b6e40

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
import Theorems.hex_ab.hex_f3.Thm_Formalism_MainNotions_PGAL_map_conj_inv
import Theorems.hex_c0.hex_56.Thm_Formalism_MainNotions_PGAL_frS_conj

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
theorem _root_.solution (A : HLat K) (hA : ∀ v, IsUnit (A.X v).det) (s : K →+* ℂ) (hs : ComplexEmbedding.conjugate s ≠ s) (x : A.V) :
    ptS A (ComplexEmbedding.conjugate s) x = cj (ptS A s x) := by
  unfold ptS cj
  rw [frS_conj A s hs, map_conj_inv _ (frS_det A hA s)]
  show WithLp.toLp 2 _ = WithLp.toLp 2 _
  congr 1
  funext i
  exact (RingHom.map_mulVec (starRingEnd ℂ) (frS A s)⁻¹ (fun i => s (A.b.repr x i)) i).symm
end Formalism.MainNotions.PGAL
