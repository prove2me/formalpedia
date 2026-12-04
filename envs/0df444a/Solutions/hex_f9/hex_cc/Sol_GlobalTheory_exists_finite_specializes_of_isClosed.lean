-- Prove2me | solution 1 for GlobalTheory.exists_finite_specializes_of_isClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:30:00.076487+00:00
-- url     : https://prove2.me/submissions/f45ecdcf-e879-45a2-8bd2-f42ee63df439

import Mathlib
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_dc.hex_26.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthRestrictScalarsEqSumInertiaDegOfSubset
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSmulEqMapOfIsCompactOfIsQuasiSeparated
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.QCoh
universe u v
open GlobalTheory
variable {T : Type*} [TopologicalSpace T] [QuasiSober T] [NoetherianSpace T]
namespace GlobalTheory
theorem _root_.solution {Z : Set T} (hZ : IsClosed Z) :
    ∃ S : Set T, S.Finite ∧ S ⊆ Z ∧ ∀ x ∈ Z, ∃ y ∈ S, y ⤳ x := by
  obtain ⟨C, hC, hc, hi, rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  have := hC.to_subtype
  refine ⟨Set.range fun c : C => (hi c.1 c.2).genericPoint, Set.finite_range _, ?_, ?_⟩
  · rintro _ ⟨c, rfl⟩
    exact ⟨c.1, c.2, ((hi c.1 c.2).isGenericPoint_genericPoint (hc c.1 c.2)).mem⟩
  · rintro x ⟨c, hc', hx⟩
    exact ⟨_, ⟨⟨c, hc'⟩, rfl⟩, ((hi c hc').isGenericPoint_genericPoint (hc c hc')).specializes hx⟩
end GlobalTheory
