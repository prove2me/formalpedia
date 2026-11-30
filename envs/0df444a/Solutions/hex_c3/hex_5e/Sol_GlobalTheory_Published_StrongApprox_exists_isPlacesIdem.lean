-- Prove2me | solution 1 for GlobalTheory.Published.StrongApprox.exists_isPlacesIdem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:48:13.251888+00:00
-- url     : https://prove2.me/submissions/10d1d0a4-da84-4a9f-a7df-4efe4286bf18

import Mathlib
import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_c0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmDataIsCMExtAndGramIsHermND
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Theorems.hex_fe.hex_7d.Thm_GlobalTheory_Published_StrongApprox_evalV_single_same
import Theorems.hex_36.hex_28.Thm_GlobalTheory_Published_StrongApprox_evalV_single_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Published.StrongApprox
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
namespace GlobalTheory.Published.StrongApprox
theorem _root_.solution (S₁ : Finset (InfinitePlace F)) (S₂ : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ ε, IsPlacesIdem S₁ S₂ ε := by
  classical
  refine ⟨pairA F (fun w => if w ∈ S₁ then 1 else 0) (∑ v ∈ S₂, singleV F v 1), ?_, ?_, ?_, ?_⟩
  · intro w hw
    exact if_pos hw
  · intro w hw
    exact if_neg hw
  · intro v hv
    change evalV F v (∑ v ∈ S₂, singleV F v 1) = 1
    rw [map_sum, Finset.sum_eq_single v, evalV_single_same]
    · intro u _ hu
      exact evalV_single_ne hu.symm _
    · intro h; exact absurd hv h
  · intro v hv
    change evalV F v (∑ v ∈ S₂, singleV F v 1) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero fun u hu => evalV_single_ne (fun h : v = u => hv (h ▸ hu)) _
end GlobalTheory.Published.StrongApprox
