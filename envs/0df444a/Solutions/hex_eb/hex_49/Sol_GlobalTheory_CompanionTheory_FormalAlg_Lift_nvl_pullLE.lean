-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.Lift.nvl_pullLE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:51:24.741687+00:00
-- url     : https://prove2.me/submissions/ff4afe18-ec01-444d-829f-17ce4cfccaf9

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_4f.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningRestrictionCompatibleOpens
import Definitions.hex_fb.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalLiftSectionsNonvanishing
import Theorems.hex_73.hex_7b.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_mem_nvl_iff
import Theorems.hex_0d.hex_38.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_nvl_le
import Theorems.hex_9f.hex_ef.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_exists_chart
import Theorems.hex_fc.hex_85.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_basicOpen_appLE
import Theorems.hex_6a.hex_3e.Thm_GlobalTheory_AbLaw_SecOn_coord_pullLE
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
variable {X X' : Scheme.{0}}
namespace GlobalTheory.CompanionTheory.FormalAlg.Lift
theorem _root_.solution {M : LB X} {V : X.Opens} (hM : M.IsLB) (π : X' ⟶ X) {V' : X'.Opens}
    (e : V' ≤ π ⁻¹ᵁ V) (s : SecOn M V) :
    nvl (SecOn.pullLE M π V V' e s) = V' ⊓ π ⁻¹ᵁ nvl s := by
  ext p
  show p ∈ nvl (SecOn.pullLE M π V V' e s) ↔ p ∈ V' ⊓ π ⁻¹ᵁ nvl s
  by_cases hp : p ∈ V'
  · obtain ⟨c, hc⟩ := exists_chart hM (π p)
    have hpV : π p ∈ V := e hp
    let j : (M.pull π).ι := fun _ => c
    have hj : p ∈ (M.pull π).U j := by
      show p ∈ (LB.wchart M _ j)
      exact Set.mem_iInter.2 fun _ => hc
    rw [mem_nvl_iff _ j ⟨hp, hj⟩, SecOn.coord_pullLE, basicOpen_appLE]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨hp, (mem_nvl_iff s c ⟨hpV, hc⟩).2 h⟩
    · rintro ⟨-, h⟩
      exact ⟨⟨hp, hj⟩, (mem_nvl_iff s c ⟨hpV, hc⟩).1 h⟩
  · exact ⟨fun h => absurd (nvl_le _ h) hp, fun h => absurd h.1 hp⟩
end GlobalTheory.CompanionTheory.FormalAlg.Lift
