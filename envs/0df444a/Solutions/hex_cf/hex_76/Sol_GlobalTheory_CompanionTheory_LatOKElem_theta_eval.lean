-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatOKElem.theta_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:29:51.639008+00:00
-- url     : https://prove2.me/submissions/c702a8dc-55df-4771-8ac1-7ffef6bf2339

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_9a.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegerMemLatticeSubBound
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatOKElem
variable (l : ℕ) [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.LatOKElem
theorem _root_.solution (E₀ : ℤ_[l][X]) (a : Ainf l) (xa : PadicAlgCl l)
    (ha : ((theta0 l a : OC l) : ℂ_[l]) = (xa : ℂ_[l])) :
    ((theta0 l ((E₀.map (IsPerfectoidField.padicIntToWitt (K := ℂ_[l]) l)).eval a) : OC l) : ℂ_[l]) =
      ((aeval xa (E₀.map (PadicInt.Coe.ringHom (p := l))) : PadicAlgCl l) : ℂ_[l]) := by
  let ρ : Ainf l →+* ℂ_[l] := (normInteger ℂ_[l]).subtype.comp (theta0 l)
  have ha' : ρ a = algebraMap (PadicAlgCl l) ℂ_[l] xa := ha
  have hA : aeval xa (E₀.map (PadicInt.Coe.ringHom (p := l))) =
      eval₂ ((algebraMap ℚ_[l] (PadicAlgCl l)).comp (PadicInt.Coe.ringHom (p := l))) xa E₀ := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [hA]
  change ρ _ = algebraMap (PadicAlgCl l) ℂ_[l] _
  rw [Polynomial.eval_map, Polynomial.hom_eval₂, ha', Polynomial.hom_eval₂]
  congr 1
  ext q
  exact fontaineTheta_padicIntToWitt l q
end GlobalTheory.CompanionTheory.LatOKElem
