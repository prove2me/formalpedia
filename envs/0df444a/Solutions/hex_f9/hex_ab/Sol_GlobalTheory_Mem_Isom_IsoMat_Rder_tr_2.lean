-- Prove2me | solution 2 for GlobalTheory.Mem.Isom.IsoMat.Rder_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T22:25:29.052038+00:00
-- url     : https://prove2.me/submissions/bfb69762-5d3a-468c-8359-18908059e64b

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousAdelicUnitaryEmbedding
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_ec.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousKapSymm
import Theorems.hex_d5.hex_85.Thm_GlobalTheory_Mem_Isom_IsoMat_kap_symm_apply
import Theorems.hex_e9.hex_71.Thm_GlobalTheory_Mem_Isom_IsoMat_kap_oneP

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
theorem _root_.solution (hθ : IsInfFam θ) {τ : D.what₂.Tau} {Y : Matrix (Fin V'.rank) (Fin V'.rank) ℂ} (hY : Y ∈ lieAt V' τ) (φ : GA D V → ℂ) :
    Rder θ V' τ Y (I.tr φ) = I.tr (Rder θ V τ (I.symm.adP τ Y) φ) := by
  funext h
  unfold Rder tr
  congr 1
  funext t
  rw [map_mul, I.kap_symm_apply (oneP θ V' τ Y t), I.symm.kap_oneP hθ hY]
end GlobalTheory.Mem.Isom.IsoMat
