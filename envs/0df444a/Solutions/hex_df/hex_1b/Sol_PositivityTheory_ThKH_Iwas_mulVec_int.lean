-- Prove2me | solution 1 for PositivityTheory.ThKH.Iwas.mulVec_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T04:05:42.922353+00:00
-- url     : https://prove2.me/submissions/857303f6-0ead-4597-99c1-d6b943f83cc3

import Definitions.hex_d4.hex_06.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_InertDef
import Definitions.hex_7d.hex_51.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasLoc
import Definitions.hex_b8.hex_71.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasFrame
import Definitions.hex_cd.hex_fb.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasAd
import Definitions.hex_9f.hex_14.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasMain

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
open GlobalTheory.CompanionTheory.VacLoc.BigCellLocal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {v : Pl F} {w : HeightOneSpectrum (𝓞 E)}
variable (hw : IsInertAt F E v w) (h : w.under (𝓞 F) = v) {W : Spc F E n} {a : GL (Fin n) (w.adicCompletion E)}
  (ha : IsFrameAt w W.L a)
namespace PositivityTheory.ThKH.Iwas
theorem _root_.solution {ι κ : Type} [Fintype κ] {N : Matrix ι κ (w.adicCompletion E)} (hN : ∀ i j, N i j ∈ Ov E w)
    {z : κ → w.adicCompletion E} (hz : ∀ j, z j ∈ Ov E w) (i : ι) : (N *ᵥ z) i ∈ Ov E w :=
  sum_mem fun j _ => mul_mem (hN i j) (hz j)
end PositivityTheory.ThKH.Iwas
