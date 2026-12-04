-- Prove2me | solution 1 for GlobalTheory.Mem.Isom.IsoMat.adP_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:40:44.162328+00:00
-- url     : https://prove2.me/submissions/d926ee2e-5a8d-403a-b4ef-a6f08d838873

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousAdelicUnitaryEmbedding
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_ec.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousKapSymm
import Theorems.hex_3d.hex_db.Thm_GlobalTheory_Mem_Isom_skew_rect
import Theorems.hex_6c.hex_ae.Thm_GlobalTheory_Mem_Isom_IsoMat_pT_qT
import Theorems.hex_5d.hex_03.Thm_GlobalTheory_Mem_Isom_IsoMat_qT_pT
import Theorems.hex_bb.hex_fe.Thm_GlobalTheory_Mem_Isom_IsoMat_qT_gram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Isom
open Formalism.UG (cT cT_mul cT_one)
variable {D : D7}
open GlobalTheory.Mem.Isom.IsoMat
variable {V V' : HSp D} (I : IsoMat V V')
variable {θ : InfF D}
namespace GlobalTheory.Mem.Isom.IsoMat
theorem _root_.solution {τ : D.what₂.Tau} {X : Matrix (Fin V.rank) (Fin V.rank) ℂ} (hX : X ∈ lieAt V τ) : I.adP τ X ∈ lieAt V' τ :=
  skew_rect (I.qT_gram τ) (I.qT_pT τ) (I.pT_qT τ) hX
end GlobalTheory.Mem.Isom.IsoMat
