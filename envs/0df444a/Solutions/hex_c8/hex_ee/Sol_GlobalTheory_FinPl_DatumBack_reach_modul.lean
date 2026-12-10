-- Prove2me | solution 1 for GlobalTheory.FinPl.DatumBack.reach_modul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T04:47:41.645894+00:00
-- url     : https://prove2.me/submissions/49d10e42-dc21-40e5-a067-016537562ad6

import Mathlib
import Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombAtSingleZero
import Definitions.hex_47.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceBaseVacuumDatumExistsUnique
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
import Definitions.hex_ba.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceDatumCarriedBackToBaseVacuum
import Theorems.hex_a6.hex_26.Thm_GlobalTheory_FinPl_DatumBack_heisO_comb
import Theorems.hex_10.hex_8d.Thm_P2M_GlobalTheory_FinPl_DatumBack_half_le_sum__0f00aea8c0da
import Theorems.hex_c1.hex_81.Thm_GlobalTheory_FinPl_DatumBack_mem_reach
import Theorems.hex_e1.hex_c0.Thm_GlobalTheory_FinPl_DatumBack_support_shift
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_35.hex_2d.Thm_GlobalTheory_PlaceModel_isBichar_symplO
import Theorems.hex_89.hex_9e.Thm_GlobalTheory_PlaceModel_isHalf_iff
import Theorems.hex_79.hex_d3.Thm_GlobalTheory_PlaceModel_modul_mem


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
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} {e : AE D} {Λ : AddSubgroup (WO S T)} {Φ : WO S T → ℂ}
    (he : e * cA D e = 0)
    (hsb : ∀ Θ ∈ waveSpan (fun x y : WO S T => ψ (symplO S T x y)) (half S T e) (half S T (cA D e))
      (Λ ⊓ half S T e), IsSBHalf e Λ Θ) :
    ∀ Θ ∈ reach ψ e Λ Φ, ∀ y ∈ half S T (cA D e), (fun t => ψ (symplO S T t y) * Θ t) ∈ reach ψ e Λ Φ := by
  intro Θ hΘ y hy
  obtain ⟨h1, c, hc, hc'⟩ := mem_reach.1 hΘ
  refine mem_reach.2 ⟨modul_mem (isBichar_symplO S T ψ) h1 hy, _, support_shift (φ := fun u => ψ (symplOH S T y u)) (half_le_sum' he hy) hc, fun f₀ Tm hT => ?_⟩
  rw [hT.modul Θ (hsb Θ h1) y ((isHalf_iff S T).2 hy), hc' f₀ Tm hT, heisO_comb]
end GlobalTheory.FinPl.DatumBack
