-- Prove2me | solution 1 for GlobalTheory.SmoothConv.exists_contDiff_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:01:06.110127+00:00
-- url     : https://prove2.me/submissions/a88aa722-867b-4679-a060-d57c855ad01e

import Mathlib
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_47.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContDiffExtensionOfIsClosed
import Definitions.hex_17.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothContinuousConvolutionRealPointsUnitary
import Theorems.hex_d8.hex_b3.Thm_GlobalTheory_SmoothConv_exists_retraction
import Theorems.hex_20.hex_61.Thm_GlobalTheory_SmoothConv_isClosedEmbedding_emb
import Theorems.hex_cd.hex_77.Thm_GlobalTheory_exists_contDiff_extension_of_isClosed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.SmoothConv
variable (I : AutInst)
namespace GlobalTheory.SmoothConv
theorem _root_.solution {a : I.Ginf → ℂ} (ha : SmoothInf I a) :
    ∃ A : (InfinitePlace I.F → Fin I.n → Fin I.n → ℂ) → ℂ, ContDiff ℝ ∞ A ∧ ∀ g, A (emb I g) = a g := by
  have hemb := isClosedEmbedding_emb I
  obtain ⟨A, hA, hAa⟩ := GlobalTheory.exists_contDiff_extension_of_isClosed hemb.isClosed_range
    (Function.extend (emb I) a 0) (by
      rintro _ ⟨x, rfl⟩
      choose ρ hρ using fun v => exists_retraction (x v)
      have hev : ∀ᶠ Y in 𝓝 (emb I x), ∀ v, EntrySmoothAt (fun Z => uMat (ρ v Z)) (Y v) ∧
          ∀ g : UJ (I.ε v), (fun i j => uMat g i j) = Y v → ρ v (Y v) = g :=
        Filter.eventually_all.2 fun v => ((continuous_apply v).tendsto (emb I x)).eventually (hρ v)
      obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 hev
      let R : (InfinitePlace I.F → Fin I.n → Fin I.n → ℂ) → I.Ginf := fun Y v => ρ v (Y v)
      refine ⟨U, fun Y => a (R Y), hUo, hxU, fun Y hY => ContDiffAt.contDiffWithinAt ?_, ?_⟩
      · have h1 : ContDiffAt ℝ ∞ (fun Z => emb I (R Z)) Y := by
          refine contDiffAt_pi.2 fun v => contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => ?_
          exact ((hU Y hY v).1 i j).comp Y (contDiffAt_apply ℝ _ v Y)
        have h2 : ContinuousAt R Y := hemb.isInducing.continuousAt_iff.2 h1.continuousAt
        obtain ⟨F, hF, hFa⟩ := ha (R Y)
        exact (ContDiffAt.comp (g := F) Y hF h1).congr_of_eventuallyEq (h2.eventually hFa)
      · rintro _ hy ⟨g, rfl⟩
        rw [hemb.injective.extend_apply]
        congr 1
        funext v
        exact ((hU _ hy v).2 (g v) rfl).symm)
  exact ⟨A, hA, fun g => by rw [hAa _ ⟨g, rfl⟩, hemb.injective.extend_apply]⟩
end GlobalTheory.SmoothConv
