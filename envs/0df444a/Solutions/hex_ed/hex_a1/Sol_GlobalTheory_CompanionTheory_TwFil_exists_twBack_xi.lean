-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TwFil.exists_twBack_xi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:54:14.781406+00:00
-- url     : https://prove2.me/submissions/28185fa7-5004-4dee-997d-3d8fe7079301

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_df.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistFrobeniusFiltrationCompat
import Theorems.hex_bf.hex_73.Thm_GlobalTheory_CompanionTheory_TwFil_exists_gal_xi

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
theorem _root_.solution (σ : Gal(PadicAlgCl l/K)) (A : PAlg l) :
    ∃ c : (tw σ A).W, WittVector.map (twBack σ A) A.xi = c * (tw σ A).xi := by
  obtain ⟨c, hc⟩ := exists_gal_xi σ⁻¹
  refine ⟨(tw σ A).sW c, ?_⟩
  have e : WittVector.map (twBack σ A) A.xi = (tw σ A).sW (σ⁻¹ • xi0 l) := by
    have h : WittVector.map (galOb σ) (σ⁻¹ • xi0 l) = xi0 l := smul_inv_smul σ (xi0 l)
    have e2 : (A.xi : WittVector l A.A) = (tw σ A).sW (σ⁻¹ • xi0 l) :=
      (congrArg (WittVector.map A.s) h.symm).trans (wmap_comp _ _ _).symm
    exact (wmap_id A.xi).trans e2
  rw [e, hc, map_mul]; rfl
end GlobalTheory.CompanionTheory.TwFil
