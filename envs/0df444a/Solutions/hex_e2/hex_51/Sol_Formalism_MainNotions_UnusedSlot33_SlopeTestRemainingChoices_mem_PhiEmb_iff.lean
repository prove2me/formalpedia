-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices.mem_PhiEmb_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:09:33.98542+00:00
-- url     : https://prove2.me/submissions/e59c5557-65d2-49f9-bcfd-361f2de824b7

import Mathlib
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_b8.hex_0e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SecondPropositionEveryLocalisation
import Theorems.hex_2b.hex_05.Thm_Formalism_MainNotions_UnusedSlot33_SlopeTestRemainingChoices_galE_sigmaOf
import Theorems.hex_59.hex_70.Thm_Formalism_MainNotions_UnusedSlot33_SlopeTestRemainingChoices_sigmaOf_galE
import Theorems.hex_0a.hex_5e.Thm_Formalism_FrobeniusOrbits_Final_cmType
import Theorems.hex_0c.hex_8a.Thm_Formalism_FrobeniusOrbits_hostEmb
import Theorems.hex_54.hex_dd.Thm_Formalism_HC_HostRaw_hostEmb
import Theorems.hex_1d.hex_9f.Thm_Formalism_Q3_hostEmb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot33
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.TwoAdicCyclotomicDecomposition
open Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
variable (D : D7)
namespace Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
theorem _root_.solution (φ : D.host.E →+* ℂ) :
    φ ∈ PhiEmb D ↔ φ ∈ D.host.cmType := by
  have hCM := D.host.der.cmType
  have hEmb := D.host.toHostRaw.hostEmb D.host.φ₀
  obtain ⟨σ, rfl⟩ := hEmb.2 φ
  rw [hCM.2.2 D.host.φ₀ D.host.φ₀_mem σ]
  constructor
  · rintro ⟨g, hg, hφ⟩
    have : D.host.sigmaOf g = σ := hEmb.1 hφ
    show D.host.galE σ ∈ D.R.Psi
    rw [← this, galE_sigmaOf]
    exact hg
  · intro hσ
    refine ⟨D.host.galE σ, hσ, ?_⟩
    show D.host.φ₀.comp (D.host.sigmaOf _ : D.host.E →+* D.host.E) = _
    rw [sigmaOf_galE]
end Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
