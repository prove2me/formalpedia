-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.frob_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:45:58.540678+00:00
-- url     : https://prove2.me/submissions/75d2d986-6b55-456a-a114-ecce2d601990

import Definitions.hex_86.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TopDensityNGeSixteen
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_66.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_fd.hex_c8.Def_Formalism_SharpRestriction_GlobalSchurBounds_FrameCodeOfAdditive
import Theorems.hex_1b.hex_b3.Thm_Formalism_MainNotions_Lnk_frob_mem
import Theorems.hex_63.hex_39.Thm_Formalism_BasicNotions_factClassFrob
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_cc.hex_31.Thm_Formalism_MainNotions_GlobalTheoryTheory_ConductorLiftingHypotheses_frob_mem
import Theorems.hex_2e.hex_ad.Thm_Formalism_MainNotions_LnkBr_unram_iff
import Theorems.hex_a3.hex_17.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_inertK_unram
import Theorems.hex_93.hex_17.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_unram_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LHost Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions.ZetaZeroFreeRegion Formalism.MainNotions.ZetaZeroFreeRegion.Br NumberField
  IsDedekindDomain
variable (D : D7)
namespace Formalism.MainNotions.Lnk
theorem _root_.solution {p : ℕ} (h : ZetaZeroFreeRegion.InertK D p) :
    (D.host.cls p = PrimeClass.signal → (frob D p).1 = (1, -1)) ∧
    (D.host.cls p = PrimeClass.inertClass → (frob D p).1 = c0) := by
  have hU := inertK_unram D h
  obtain ⟨hp, h2⟩ := (unram_iff D p).1 hU
  obtain ⟨P, hP, hL, σ, hσ, hg⟩ := frob_mem D p hp
  haveI := Fact.mk hp
  have hc := factClassFrob D.R D.host p h2 P σ hσ
  rw [hg] at hc
  exact ⟨hc.2.1.1, hc.2.2.1⟩
end Formalism.MainNotions.Lnk
