-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.Kap.nmHO_nmLevB_bMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:52:41.01847+00:00
-- url     : https://prove2.me/submissions/591d8fac-3dfb-41c5-af70-8e05bc5a744f

import Mathlib
import Definitions.hex_c2.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_GaloisCupProducts_HomPullGoodRHof
import Definitions.hex_85.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_FaceMapCompSuccAboveCastSucc
import Definitions.hex_77.hex_e3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CrSEqOne
import Definitions.hex_2e.hex_5c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_GaloisCupProducts_NmHONmPullBBMap
import Theorems.hex_be.hex_51.Thm_CrystallineSemistableComparison_P_prism
import Theorems.hex_ab.hex_ea.Thm_CrystallineSemistableComparison_pull_pull
import Theorems.hex_be.hex_51.Thm_GlobalTheory_DeRham_GrpMor_pull_pull
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry Limits GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Kap
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable (S : LevSys (per l K)) (hS : S.Good) (m : ℕ) (M : Model l K)
namespace CrystallineSemistableComparison.Pb.Kap
theorem _root_.solution (s : ℕ)
    (hQ₁ : ∀ T, QB (S.L (m + 1)) M s T → QA (S.L (m + 1)) M s (((nmB M (hS.lev (m + 1))).mor 0).obj T))
    (hQ₀ : ∀ T, QB (S.L m) M s T → QA (S.L m) M s (((nmB M (hS.lev m)).mor 0).obj T)) (j : ℕ) (z : HO (QA (S.L (m + 1)) M s) j) :
    nmHO (nmLevB S hS m M) 1 s j (bMap M s (hS.lev (m + 1)) hQ₁ j z) =
      bMap M s (hS.lev m) hQ₀ j (nmHO (nmLevA S hS m M) l s j z) := by
  have i1 : RingHomCompTriple (S.L (m + 1)).ι (S.dB m) ((S.dB m).comp (S.L (m + 1)).ι) := ⟨rfl⟩
  have i2 : RingHomCompTriple (S.dA m) (S.L m).ι ((S.dB m).comp (S.L (m + 1)).ι) :=
    ⟨RingHom.ext fun a => (hS.dι m a).symm⟩
  have e₁ := CrystallineSemistableComparison.pull_pull ((S.dB m).comp (S.L (m + 1)).ι) (smB M s (hS.lev (m + 1)) hQ₁).o
    (nmS (nmLevB S hS m M) 1 s).o j z
  have e₂ := CrystallineSemistableComparison.pull_pull ((S.dB m).comp (S.L (m + 1)).ι) (nmS (nmLevA S hS m M) l s).o
    (smB M s (hS.lev m) hQ₀).o j z
  exact e₁.trans ((CrystallineSemistableComparison.P.prism ((smB M s (hS.lev (m + 1)) hQ₁).o.comp (σ'' := (S.dB m).comp (S.L (m + 1)).ι) (nmS (nmLevB S hS m M) 1 s).o)
    ((nmS (nmLevA S hS m M) l s).o.comp (σ'' := (S.dB m).comp (S.L (m + 1)).ι) (smB M s (hS.lev m) hQ₀).o)
    (LevelPullbackIdentities.etaLev S hS m M s hQ₁ hQ₀) (fun T x => rfl) j z).trans e₂.symm)
end CrystallineSemistableComparison.Pb.Kap
