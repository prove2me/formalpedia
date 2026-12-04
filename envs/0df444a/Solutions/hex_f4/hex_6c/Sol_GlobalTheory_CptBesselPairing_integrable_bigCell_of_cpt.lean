-- Prove2me | solution 1 for GlobalTheory.CptBesselPairing.integrable_bigCell_of_cpt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:08:17.963799+00:00
-- url     : https://prove2.me/submissions/bb676b55-63ae-401f-b738-3c008a300a58

import Mathlib
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_20.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StandardPairingOfHeads
import Definitions.hex_c8.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadGermSmoothExtension
import Definitions.hex_25.hex_e9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialExhaustion
import Definitions.hex_d9.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AeNeZeroComplex
import Definitions.hex_1d.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MemLevelZeroOfMemGroup
import Definitions.hex_17.hex_65.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelModuleFormEqIntegralOfCompactCoeff
import Theorems.hex_ea.hex_ee.Thm_GlobalTheory_CptBesselPairing_integrable_pair_of_cor
import Theorems.hex_5c.hex_fd.Thm_GlobalTheory_CptBesselPairing_integrable_bigCell_of_radial
import Theorems.hex_ee.hex_ac.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_sf
import Theorems.hex_7e.hex_6c.Thm_Formalism_FourierDecayAlt_P_PBF_cpt_nice_bsr
import Theorems.hex_31.hex_16.Thm_Formalism_FourierDecayAlt_P_PBO_pic_cpt
import Theorems.hex_ab.hex_22.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_inner


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CptBesselPairing
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCx2
open scoped ENNReal NNReal Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace GlobalTheory.CptBesselPairing
theorem _root_.solution (hP : P5.ThmPActualCpt) (P : M.Par) (D : B.RealPlaceData P.k P.r Wp Wq)
    (X : ActualOps P.k P.r D.z D.z' D.π D.π') (μ : Measure (Mt P.k P.r))
    (L : R.LevelData (Pr (RadSp P.k P.r D.z D.z' D.π D.π')) P.r)
    (st : Fr.Start (Pr (RadSp P.k P.r D.z D.z' D.π D.π'))) (l0 : ℕ)
    (hD : IsData P D.z D.z' D.π D.π' X μ L st l0) (hl1 : 1 ≤ l0) (hlk : l0 ≤ P.k)
    (F F' : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (hF : KB.CptCoef D F) (hF' : KB.CptCoef D F') :
    Integrable (fun q => (bcWeight P.k P.r (Tz P.k P.r D.z) (Tz P.k P.r D.z') q : ℂ) *
      inner ℂ (B.hsVec (B.JF D F' (B.gq D q))) (B.hsVec (B.JF D F (B.gq D q)))) := by
  obtain ⟨K, -, -, hC, hJ⟩ := hP Wp Wq Empty P _ _ _ _ X μ L st l0 D _ _ hD hl1 hlk rfl rfl rfl rfl le_rfl le_rfl
  obtain ⟨Φ, hΦK, hΦ⟩ := PBO.pic_cpt D (K 0) hJ hF
  obtain ⟨Φ', hΦ'K, hΦ'⟩ := PBO.pic_cpt D (K 0) hJ hF'
  obtain ⟨ε, -, hn⟩ := (PBF.cpt_nice_bsr hF).1
  obtain ⟨ε', -, hn'⟩ := (PBF.cpt_nice_bsr hF').1
  have hsf := B7.sf hD.2.1
  exact integrable_bigCell_of_radial D μ hD.2.1 F F' hn.2.1 hn'.2.1 Φ Φ' hΦ hΦ'
    (integrable_pair_of_cor P _ _ _ _ μ L st K l0 hC Φ Φ' hΦK hΦ'K)
end GlobalTheory.CptBesselPairing
