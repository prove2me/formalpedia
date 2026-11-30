-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.ringDataObjects.deltaRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T17:16:51.976348+00:00
-- url     : https://prove2.me/submissions/c8734685-8878-4f9a-8a43-2aea3b4c7648

import Definitions.hex_6b.hex_af.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_DeltaRingProp
import Definitions.hex_ab.hex_d7.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_TheoremNFiveDeltaClause
import Definitions.hex_e2.hex_9c.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_DeltaRing
import Theorems.hex_b9.hex_76.Thm_Formalism_RepresentationBoundsCohomology_BR_theorem_n_five_delta_clause


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.ringDataObjects
open Formalism.NG Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities
namespace Formalism.RepresentationBoundsCohomology.ringDataObjects
theorem _root_.solution : DeltaRingProp := by
  intro O _ _ _ X d G _ _ _ t bl T r₀ π χ₁ ε g₀ eB e₁ s D hD ℓ hℓ hu s₀ hs hs2 y hy
  obtain ⟨-, -, -, -, -, hrr, -⟩ := hD
  have h1 : D.δO = ∏ i ∈ Finset.Ioo 0 t,
      ((χ₁ g₀ : O) - (χ₁ g₀ : O) * (((ε g₀)⁻¹ ^ i : Oˣ) : O)) := by
    have h2 : D.δO = ∏ i ∈ Finset.Ioo 0 t,
        ((D.rr 0 : D.X' → O) D.π' - (D.rr i : D.X' → O) D.π') := by
      show ((Pi.evalRingHom (fun _ : D.X' => O) D.π').comp D.T'.val.toRingHom) D.δ = _
      unfold RingData.δ
      rw [map_prod]; rfl
    rw [h2]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Finset.mem_Ioo] at hi
    rw [hrr 0 (by omega), hrr i hi.2]
    simp
  rw [h1]
  exact Formalism.RepresentationBoundsCohomology.BR.theorem_n_five_delta_clause O ℓ hℓ hu s₀ hs hs2 (ε g₀) y (χ₁ g₀) hy t
end Formalism.RepresentationBoundsCohomology.ringDataObjects
