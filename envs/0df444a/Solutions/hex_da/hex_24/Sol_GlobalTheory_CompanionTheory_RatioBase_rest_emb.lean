-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RatioBase.rest_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:02:37.586825+00:00
-- url     : https://prove2.me/submissions/d11764d9-ce59-42cc-b41d-4d247edf398a

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_41.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityRatioFormula
import Theorems.hex_80.hex_db.Thm_GlobalTheory_CompanionTheory_RatioBase_emb_fst
import Theorems.hex_50.hex_94.Thm_GlobalTheory_CompanionTheory_RatioBase_emb_snd_ne
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open GroundTheory.Global PositivityTheory.Rg.Base1
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RatioBase
variable {F : Type} [Field F] [NumberField F]
attribute [-instance] HeckeCharacterZeroLocus.SiegelWeilU.measAF
namespace GlobalTheory.CompanionTheory.RatioBase
theorem _root_.solution {S : Finset (HeightOneSpectrum (𝓞 F))} {G : Ainf F → ℝ} {g w : ∀ v : HeightOneSpectrum (𝓞 F), Fv F v → ℝ}
    (x₀ : Off S) (u : (Fv F x₀.1)ˣ) (a : (AF F)ˣ) : rest S G g w x₀ (emb x₀.1 u * a) = rest S G g w x₀ a := by
  unfold rest
  have h1 : ∏ v ∈ S, g v (((emb x₀.1 u * a : (AF F)ˣ) : AF F).2 v) = ∏ v ∈ S, g v ((a : AF F).2 v) := by
    refine Finset.prod_congr rfl fun v hv => ?_
    rw [emb_snd_ne (fun h => x₀.2 (by rw [← h]; exact hv))]
  have h2 : ∏ᶠ (x : Off S) (_ : x ≠ x₀), w x.1 (((emb x₀.1 u * a : (AF F)ˣ) : AF F).2 x.1) =
      ∏ᶠ (x : Off S) (_ : x ≠ x₀), w x.1 ((a : AF F).2 x.1) := by
    refine finprod_congr fun x => finprod_congr fun hx => ?_
    rw [emb_snd_ne (fun h => hx (Subtype.ext h))]
  rw [emb_fst, h1, h2]
end GlobalTheory.CompanionTheory.RatioBase
