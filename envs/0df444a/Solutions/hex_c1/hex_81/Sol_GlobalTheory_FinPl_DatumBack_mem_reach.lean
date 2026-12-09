-- Prove2me | solution 1 for GlobalTheory.FinPl.DatumBack.mem_reach
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T18:42:00.002667+00:00
-- url     : https://prove2.me/submissions/c0f44a53-ef72-4c27-b447-ce25d914f9b2

import Mathlib
import Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombAtSingleZero
import Definitions.hex_47.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceBaseVacuumDatumExistsUnique
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
import Definitions.hex_ba.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceDatumCarriedBackToBaseVacuum
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastKer lastPair)
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.DatumBack
open GlobalTheory.PlaceModel GlobalTheory.PlaceDatum GlobalTheory.FinPl.OverProof GlobalTheory.FinPl.LatMem
variable {D : D7} {S T : HSp D}
namespace GlobalTheory.FinPl.DatumBack
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} {e : AE D} {Λ : AddSubgroup (WO S T)} {Φ Θ : WO S T → ℂ} :
    Θ ∈ reach ψ e Λ Φ ↔ Θ ∈ waveSpan (fun x y : WO S T => ψ (symplO S T x y)) (half S T e) (half S T (cA D e))
      (Λ ⊓ half S T e) ∧ ∃ c : WO S T →₀ ℂ, (∀ u ∈ c.support, u ∈ half S T (e + cA D e)) ∧
      ∀ f₀ Tm, IsPlaceModel ψ (symplO S T) (heisO ψ S T) e Λ 1 f₀ Tm → Tm Θ = comb ψ S T c (Tm Φ) := Iff.rfl
end GlobalTheory.FinPl.DatumBack
