-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LogAlgPf.FF_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T16:56:01.932156+00:00
-- url     : https://prove2.me/submissions/e945dec1-38c7-4ffb-92d9-ed72dff91546

import Mathlib
import Definitions.hex_7d.hex_d8.Def_GroundTheory_PAdicHodge_LogMul
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_e6.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatDegreeLgLe
import Theorems.hex_09.hex_73.Thm_GlobalTheory_CompanionTheory_LogAlgPf_DP_comb
import Theorems.hex_3e.hex_98.Thm_GlobalTheory_CompanionTheory_LogAlgPf_Lg_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LogAlgPf
open Polynomial
variable {S : Type*} [CommRing S] [Algebra ℚ S]
namespace GlobalTheory.CompanionTheory.LogAlgPf
theorem _root_.solution {T : Subring S} {x y : S} (hx : DP T x) (hy : DP T y) {N M : ℕ} (hNM : N ≤ M) :
    ∃ c ∈ T, FF M x y - FF N x y = (N.factorial : S) * c := by
  obtain ⟨a, ha, ea⟩ := Lg_sub (hx.comb hy) hNM
  obtain ⟨b, hb, eb⟩ := Lg_sub hx hNM
  obtain ⟨c, hc, ec⟩ := Lg_sub hy hNM
  refine ⟨a - b - c, T.sub_mem (T.sub_mem ha hb) hc, ?_⟩
  unfold FF
  linear_combination ea - eb - ec
end GlobalTheory.CompanionTheory.LogAlgPf
