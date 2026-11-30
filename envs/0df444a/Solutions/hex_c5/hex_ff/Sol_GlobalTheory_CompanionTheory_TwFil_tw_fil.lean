-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TwFil.tw_fil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:09:57.590857+00:00
-- url     : https://prove2.me/submissions/bd5b268a-dd6f-4552-af19-fd4a4b6369a5

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_df.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistFrobeniusFiltrationCompat
import Theorems.hex_cc.hex_5e.Thm_GlobalTheory_CompanionTheory_TwFil_twist_acrisZero_preserves_filtration
import Theorems.hex_d3.hex_48.Thm_GlobalTheory_CompanionTheory_TwFil_twAcr_fil
import Theorems.hex_0d.hex_29.Thm_GlobalTheory_CompanionTheory_TwFil_twAcr_bijective
import Theorems.hex_ee.hex_9b.Thm_GlobalTheory_CompanionTheory_TwFil_twAcr_phi
import Theorems.hex_b5.hex_5b.Thm_GlobalTheory_CompanionTheory_TwFil_frob_pfil0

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
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] (A : PAlg l) {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
    (σ : Gal(PadicAlgCl l/K)), (∀ x ∈ (tw σ A).Fil0 1, (pdOk_twId σ A).acr0 x ∈ A.Fil0 1) ∧
    (∀ x ∈ A.PFil0, A.pdOk_frob.acr0 x ∈ Ideal.span {(l : A.Acr0)}) ∧
    (∀ n r, ∀ x ∈ (tw σ A).Fil n r, twAcr σ A n x ∈ A.Fil n r) ∧
    (∀ n, Function.Bijective (twAcr σ A n)) ∧
    ∀ n x, twAcr σ A n ((tw σ A).phi n x) = A.phi n (twAcr σ A n x) :=
  fun A _ σ => ⟨twist_acrisZero_preserves_filtration σ A 1, frob_pfil0 A, twAcr_fil σ A, twAcr_bijective σ A, twAcr_phi σ A⟩
end GlobalTheory.CompanionTheory.TwFil
