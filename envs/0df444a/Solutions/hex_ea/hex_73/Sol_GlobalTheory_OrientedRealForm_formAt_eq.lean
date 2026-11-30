-- Prove2me | solution 1 for GlobalTheory.OrientedRealForm.formAt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:40:07.404424+00:00
-- url     : https://prove2.me/submissions/ab04b8f4-473e-4087-aaa2-894cf0904526

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_de.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ComplexEmbeddingHermitianQuadrupleSum
import Definitions.hex_7a.hex_45.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StarTraceHerm
import Definitions.hex_57.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRealPlaceSymplecticFormPositiveComplexStru
import Theorems.hex_34.hex_8b.Thm_GlobalTheory_OrientedRealForm_map_inv_of_det_ne
import Theorems.hex_fc.hex_da.Thm_GlobalTheory_OrientedRealForm_trace_eq_sum
import Theorems.hex_c8.hex_44.Thm_Formalism_L2_Theta_gram_det_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.OrientedRealForm
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis
variable {D : D7}
namespace GlobalTheory.OrientedRealForm
theorem _root_.solution (S T : HSp D) (τ : D.what₂.Tau) (x y : Matrix (Fin T.rank) (Fin S.rank) ℂ) :
    formAt S T τ x y =
      2 * (tauE D τ D.host.xi0 * ((gramAt D S τ)⁻¹ * yᴴ * gramAt D T τ * x).trace).re := by
  rw [trace_eq_sum]
  unfold formAt gramAt
  rw [map_inv_of_det_ne _ _ (gram_det_ne S)]
  rfl
end GlobalTheory.OrientedRealForm
