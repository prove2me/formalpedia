-- Prove2me | Theorems.hex_04.hex_a1.Thm_GlobalTheory_LogBack_exists_dual
-- name    : GlobalTheory.LogBack.exists_dual
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:55:43.45848+00:00
-- url     : https://prove2.me/theorems/04a1c8e6-5596-5215-9565-e79f6be2e972
-- title:
--   Log Back: exists dual
-- statement:
--   The Log Back construction uses the exists dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogVectorFieldMemMaxIdealSmulOfVanishing.lean#L78-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogVectorFieldMemMaxIdealSmulOfVanishing.lean#L78-L106

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_4c.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopLePreimageOfClosedPoint
import Definitions.hex_3e.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLogVectorFieldBasisToroidalModelSnc
import Definitions.hex_c8.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowSmulEqLogDerivationExtendLocalizationAw
import Definitions.hex_67.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowSmulEqOfLogDerivationExtendEq
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_59.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogVectorFieldMemMaxIdealSmulOfVanishing
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_da.hex_8b.Thm_GlobalTheory_SS_StalkDer_exists_dual
import Theorems.hex_6f.hex_23.Thm_GlobalTheory_Toroidal_IsPartOfBasis_exists_dual
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LogBack
open IsLocalRing GlobalTheory.LogDerProj GlobalTheory.LogBasis

theorem GlobalTheory.LogBack.exists_dual {K R : Type} [CommRing K] [CommRing R] [Algebra K R]
    {n : ℕ} (z : Fin n → R) (bΩ : Module.Basis (Fin n) R Ω[R⁄K])
    (hb : ∀ i, bΩ i = KaehlerDifferential.D K R (z i)) :
    ∃ d : Fin n → Derivation ℤ R R, (∀ k l, d k (z l) = if k = l then 1 else 0) ∧
      (∀ k a, d k (algebraMap K R a) = 0) ∧
      ∀ D : Derivation ℤ R R, (∀ a, D (algebraMap K R a) = 0) → D = ∑ k, D (z k) • d k := by sorry
