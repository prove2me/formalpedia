-- Prove2me | Theorems.hex_2b.hex_7a.Thm_GlobalTheory_FormalOrigin_Extend_derivation_extends
-- name    : GlobalTheory.FormalOrigin.Extend.derivation_extends
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:35:33.520359+00:00
-- url     : https://prove2.me/theorems/2b7adea4-daee-5b01-aecf-38284d36f301
-- title:
--   Extend: derivation extends
-- statement:
--   The Extend construction uses the derivation extends property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivationExtendsTaylorPowerSeriesRing.lean#L33-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivationExtendsTaylorPowerSeriesRing.lean#L33-L137

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_b4.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationTaylorPowerSeriesOfDerivationsKill
import Definitions.hex_b2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorIsRingHom
import Definitions.hex_e5.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfForallMemFilt
import Definitions.hex_56.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoeffwiseDerivationMvPowerSeriesStatement
import Definitions.hex_cc.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSolveMvPowerSeriesMatrixIdentityConstStatement
import Definitions.hex_64.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSingleDerivationTaylorPowerSeriesStatement
import Definitions.hex_3c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPowerSeriesDegreeAdicFiltrationMulLeStatement
import Definitions.hex_fc.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoordinatePolynomialSubMemMaximalIdealPowStatement
import Definitions.hex_78.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationExtendsTaylorPowerSeriesRing
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_e5.hex_45.Thm_ReciprocityTheory_AnForm_R_JacobianCriterionAlt_taylor
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.FormalOrigin GlobalTheory.FormalOrigin.Extend
open GlobalTheory GlobalTheory.FormalOrigin GlobalTheory.FormalOrigin.Extend

theorem GlobalTheory.FormalOrigin.Extend.derivation_extends : ∀ (R A : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] [Algebra ℚ R] [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (inc : R →+* A) (ev : A →+* R), (∀ r, ev (inc r) = r) → ∀ (n : ℕ) (ds : Fin n → Derivation ℤ A A) (z : Fin n → A), (∀ i, ev (z i) = 0) → (∀ a i, ev (ds a (z i)) = if a = i then 1 else 0) → maximalIdeal A = (maximalIdeal R).map inc ⊔ Ideal.span (Set.range z) → (∀ a r, ds a (inc r) = 0) → ∀ (d : Derivation ℤ A A) (D : Derivation ℤ R R), (∀ r, d (inc r) = inc (D r)) → ∃ dΩ : Derivation ℤ (MvPowerSeries (Fin n) R) (MvPowerSeries (Fin n) R), (∀ r, dΩ (MvPowerSeries.C r) = MvPowerSeries.C (D r)) ∧ ∀ f, dΩ (taylor ev (fun i => ⇑(ds i)) f) = taylor ev (fun i => ⇑(ds i)) (d f) := by sorry
