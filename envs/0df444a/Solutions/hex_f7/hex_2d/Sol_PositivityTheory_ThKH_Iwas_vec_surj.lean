-- Prove2me | solution 1 for PositivityTheory.ThKH.Iwas.vec_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T04:32:35.504768+00:00
-- url     : https://prove2.me/submissions/ecacf451-fbcf-4cc4-b7b2-823031381d26

import Definitions.hex_d4.hex_06.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_InertDef
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_cd.hex_fb.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasAd
import Theorems.hex_32.hex_e9.Thm_PositivityTheory_ThKH_Iwas_comp_sgE
import Theorems.hex_70.hex_63.Thm_PositivityTheory_ThKH_Iwas_at_sgE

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
variable {ι : Type}
namespace PositivityTheory.ThKH.Iwas
theorem _root_.solution (h : w.under (𝓞 F) = v) (z : ι → w.adicCompletion E) :
    ∃ y : ι → AE F E, At (evFin F v) y ∧ piE h ∘ y = z := by
  choose x hx using fun i => toCompl_surjective h (z i)
  exact ⟨fun i => sgE E v (x i), fun u hu => funext fun i => at_sgE _ u hu, funext fun i => by
    change toCompl h (compFin F E v (sgE E v (x i))) = _
    rw [comp_sgE, hx]⟩
end PositivityTheory.ThKH.Iwas
