-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.SF.rr_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:20:33.035053+00:00
-- url     : https://prove2.me/submissions/b7bb2279-be6e-4d5d-a3f5-5d432a633bbb

import Definitions.hex_09.hex_54.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_ChainWithExtensionOfSplit
import Definitions.hex_ab.hex_65.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_SurjectionOfRankOneIdempotent
import Definitions.hex_51.hex_ee.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_IdempotentRankOneAtPoint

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
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.SF
open Formalism.NG Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.ringDataObjects
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {X d G : Type}
  [Fintype d] [DecidableEq d] [Group G] {t : ℕ} {bl : d → Fin (t + 1)} {T : Subalgebra O (X → O)}
  {r₀ : G →* (X → Matrix d d O)} {π : X} {χ₁ ε : G →* Oˣ} {g₀ : G} {eB e₁ s : X → Matrix d d O}
  {D : RingData O X d G t bl}
namespace Formalism.RepresentationBoundsCohomology.SF
theorem _root_.solution (hD : RingDef O T r₀ π χ₁ ε g₀ eB e₁ s D) (c : Fin (t + 1)) (i : ℕ) (hi : i < t)
    (m : blockRestrictedRepresentationType bl D.ρk c) : D.rr i • m = ((χ₁ g₀ : O) * (((ε g₀)⁻¹ ^ i : Oˣ) : O)) • m := by
  obtain ⟨-, -, -, -, -, hrr, -, -, -, -, hTB, -⟩ := hD
  rw [hTB, hrr i hi]
end Formalism.RepresentationBoundsCohomology.SF
