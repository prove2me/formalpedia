-- Prove2me | solution 1 for PositivityTheory.ThKH.Iwas.at_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:54:48.168784+00:00
-- url     : https://prove2.me/submissions/02085900-4406-43f3-accd-2c218b8cc034

import Definitions.hex_d4.hex_06.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_InertDef
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_cd.hex_fb.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasAd
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKH PositivityTheory.ThKH.Iwas
open scoped Matrix TensorProduct
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LFun.InertChart GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG PositivityTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {v : Pl F} {w : HeightOneSpectrum (𝓞 E)}
variable {ι κ μ : Type}
omit [NumberField E]
namespace PositivityTheory.ThKH.Iwas
theorem _root_.solution {M : Matrix ι κ (AE F E)} (hM : At (evFin F v) M) : At (evFin F v) (M.map (cA σ)) := fun u hu =>
  Matrix.ext fun i j => by
    change u • cA σ (M i j) = 0
    rw [← map_smul, show u • M i j = 0 from congrFun (congrFun (hM u hu) i) j, map_zero]
end PositivityTheory.ThKH.Iwas
