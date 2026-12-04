-- Prove2me | solution 1 for GlobalTheory.CharValCompare.mem_localization_pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:45:54.832474+00:00
-- url     : https://prove2.me/submissions/91191d11-4d78-4c4a-83d3-acd229808aea

import Mathlib
import Definitions.hex_16.hex_7e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ScalarCharacterTwist
import Definitions.hex_96.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_CharacterValuation
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_94.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LiesOverSpanOfNatCastMemHeightOne
import Definitions.hex_55.hex_44.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExpNegOneLtOne
import Definitions.hex_22.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormOneDetIdealTransportedLattice
import Theorems.hex_9c.hex_0e.Thm_GlobalTheory_CharValCompare_mem_pull
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_CharValCompare_mem_pushP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.CharValCompare
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.IndefiniteRowSideFullHecke
variable {E E' : Type} [Field E] [Field E'] (e : E ≃+* E')
namespace GlobalTheory.CharValCompare
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) (I : Submodule (𝓞 E') E') (x : E) :
    x ∈ localization₂ P.asIdeal (pull e I) ↔ e x ∈ localization₂ (pushP e P).asIdeal I := by
  constructor
  · rintro ⟨s, hs, h⟩
    refine ⟨RingOfIntegers.mapRingEquiv e s, ?_, by rwa [mem_pull, map_osmul] at h⟩
    intro hm
    have h2 : RingOfIntegers.mapRingEquiv e.symm (RingOfIntegers.mapRingEquiv e s) = s :=
      RingOfIntegers.ext (e.symm_apply_apply _)
    exact hs (h2 ▸ (mem_pushP e P _).1 hm)
  · rintro ⟨s, hs, h⟩
    refine ⟨RingOfIntegers.mapRingEquiv e.symm s, hs, ?_⟩
    have := map_osmul e.symm s (e x)
    rw [e.symm_apply_apply] at this
    rwa [mem_pull, ← this, e.apply_symm_apply]
end GlobalTheory.CharValCompare
