-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TwFil.twAcr_fil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:04:00.609839+00:00
-- url     : https://prove2.me/submissions/ec19d531-385d-43dd-960d-2a03dcb69a6d

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_df.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistFrobeniusFiltrationCompat
import Theorems.hex_47.hex_98.Thm_GlobalTheory_CompanionTheory_TwFil_exists_twId_xi
import Theorems.hex_63.hex_4c.Thm_GlobalTheory_CompanionTheory_TwFil_acr_fil_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwFil
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace GlobalTheory.CompanionTheory.TwFil
theorem _root_.solution (σ : Gal(PadicAlgCl l/K)) (A : PAlg l) (n r : ℕ) :
    ∀ x ∈ (tw σ A).Fil n r, twAcr σ A n x ∈ A.Fil n r := by
  obtain ⟨c, hc⟩ := exists_twId_xi σ A
  exact acr_fil_of (pdOk_twId σ A) hc n r
end GlobalTheory.CompanionTheory.TwFil
