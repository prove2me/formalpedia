-- Prove2me | solution 1 for GlobalTheory.TopLaw.locTop_extI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:22:16.965484+00:00
-- url     : https://prove2.me/submissions/7a26bc02-49a1-4435-972c-d7940fffdc70

import Mathlib
import Definitions.hex_15.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwistedStartColumnReading
import Definitions.hex_c8.hex_19.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CardStabilizerForgetFr
import Definitions.hex_b8.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelGroupNeTopNeBot
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
import Definitions.hex_8b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormEqOfSplitFactor
import Definitions.hex_6e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HomConjEquivMemHomAt
import Definitions.hex_b3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiTopInvariant
import Definitions.hex_a0.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntAtFormOfMemStdAt
import Definitions.hex_ab.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiTopSource
import Definitions.hex_62.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiTopTargetGen
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiTopTargetSym
import Definitions.hex_b9.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiTopTargetTwist
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulCompSmul
import Theorems.hex_dd.hex_c4.Thm_GlobalTheory_TopStep_atNL_last
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.TopStep
noncomputable section
open GlobalTheory GlobalTheory.TopLaw
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)} {m2 : ℕ}
namespace GlobalTheory.TopLaw
theorem _root_.solution (P : rowSG Pr sel mu) (j : GLint X.E (R.N R.m - 1) P.1) (y : HomE X.E (R.N (m2 + 1)) (R.N R.m))
    (y' : Sp X.E (R.N (m2 + 1))) :
    locTop Ch sel mu cst m2 P ((extI (N_m_succ R) P.1 j).1.toLinearMap ∘ₗ y) y' =
      PhiTop Ch mu cst.sharp m2 P.1
          (j.1.toLinearMap ∘ₗ (prXp X.E R ∘ₗ y ∘ₗ LinearMap.funLeft X.E X.E (Fin.castAdd (cOf R (m2 + 1))))) *
        ftY sel mu cst P (atNL X.E (R.N R.m) (R.N R.m - 1) ∘ₗ y) y' := by
  unfold locTop
  congr 2
  · exact LinearMap.ext fun v => prH_sumE (N_m_succ R) _ _ _
  · refine LinearMap.ext fun v => (atNL_last _).trans ((sumE_last (N_m_succ R) _ _ _).trans ?_)
    rw [Units.val_one, one_mul]
    exact (atNL_last (y v)).symm
end GlobalTheory.TopLaw
