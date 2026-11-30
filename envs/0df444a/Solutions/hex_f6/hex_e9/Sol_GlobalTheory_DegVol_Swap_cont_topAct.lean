-- Prove2me | solution 1 for GlobalTheory.DegVol.Swap.cont_topAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:32:39.881325+00:00
-- url     : https://prove2.me/submissions/2149366f-24f3-499e-a6e1-8305ffe2d885

import Mathlib
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsFundOne
import Definitions.hex_33.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UEmbMulPEl
import Definitions.hex_b5.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LebesgueCommonStabilizerEqRadicalLeviMap
import Theorems.hex_08.hex_6f.Thm_GlobalTheory_Amp_Swap_cont_parAct


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.DegVol
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegVol GlobalTheory.DegVol.Swap
open GlobalTheory.Amp.Swap
variable {k r j : ℕ}
namespace GlobalTheory.DegVol.Swap
theorem _root_.solution (β : Fin r → ℕ) :
    Continuous fun q : (UTin β → ℂ) × PTop k r j => topAct (upperIn β q.1) q.2 := by
  have h1 : Continuous fun q : (UTin β → ℂ) × PTop k r j =>
      ((extZ (fun p : UT r => β p.1.1 = β p.1.2) ℂ q.1, (extR k r j q.2.1, extS r j q.2.2)) : (UT r → ℂ) × PPar k r) :=
    ((LinearMap.continuous_of_finiteDimensional _).comp continuous_fst).prodMk
      (((LinearMap.continuous_of_finiteDimensional _).comp continuous_snd.fst).prodMk
        ((LinearMap.continuous_of_finiteDimensional _).comp continuous_snd.snd))
  have h2 := (cont_parAct k r).comp h1
  exact ((resZ (fun a : Fin r => j ≤ a.val) (Fin (k + 1) → ℂ)).continuous_of_finiteDimensional.comp h2.fst).prodMk
    ((resS r j).continuous_of_finiteDimensional.comp h2.snd)
end GlobalTheory.DegVol.Swap
