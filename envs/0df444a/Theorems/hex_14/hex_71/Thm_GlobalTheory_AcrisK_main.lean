-- Prove2me | Theorems.hex_14.hex_71.Thm_GlobalTheory_AcrisK_main
-- name    : GlobalTheory.AcrisK.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:20:22.246688+00:00
-- url     : https://prove2.me/theorems/1471ad0d-1060-5c48-a54c-6b957ac570f5
-- title:
--   Acris K: main
-- statement:
--   The Acris K construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsKerPowDvd.lean#L413-L429
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsKerPowDvd.lean#L413-L429

import Mathlib
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_d4.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffMapEqZero
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_db.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueIsEval
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_48.hex_ec.Thm_GlobalTheory_AinfK_main
import Theorems.hex_62.hex_d7.Thm_GlobalTheory_ArtinSchreierWitt_main
import Theorems.hex_c2.hex_80.Thm_GlobalTheory_Cyc_IoMap_main
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_DiscEval_main
import Theorems.hex_33.hex_c0.Thm_GlobalTheory_HWL_TensorWitt_main
import Theorems.hex_ff.hex_f6.Thm_GlobalTheory_IsolatedTheoremThree_main
import Theorems.hex_69.hex_8e.Thm_GlobalTheory_LTLog_main
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_MemLoc_SecUniq_main
import Theorems.hex_d4.hex_d2.Thm_GlobalTheory_Per_AinfComplete_main
import Theorems.hex_6a.hex_22.Thm_GlobalTheory_WittTensorFixed_main
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.BKReal GlobalTheory.Prism IsLocalRing Formalism.BasicNotions.Examples₂.LB GlobalTheory.MemLoc GlobalTheory.AinfK GlobalTheory.DiscEval
open GroundTheory.LocalField.FormalGroup
open scoped Formalism.Per TensorProduct
open GlobalTheory GlobalTheory.AcrisK
variable {l : ℕ} [hl : Fact l.Prime] (K : FinExt l)
variable {K}
variable (K)
variable {K}
variable (K)
variable {K}

theorem GlobalTheory.AcrisK.main : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l),
    IsAdicComplete (Ideal.span {(l : CK K)}) (CK K) ∧ Function.Injective (toB K) ∧
    (∀ b, equivPK K (inP K b) = b ⊗ₜ[W0 K] (1 : ↥K.1)) ∧ (∀ c, equivPK K (inK K c) = (1 : BcrisP l) ⊗ₜ[W0 K] c) ∧
    ∀ (π : ↥(OL K)) (hπ : Irreducible π) (f : PowerSeries ↥(OL K)) (hf : IsLubinTateSeries π f) (x : AK K),
      thetaK K x = 0 →
      (∃ D N : ℕ, 0 < N ∧ ∀ k : ℕ, ∃ z : CK K,
        (l : BK K) ^ D * (inK K (PowerSeries.coeff k (LTLog.log ↥K.1 hπ hf)) * toB K (ofA K x) ^ k) =
          toB K ((l : CK K) ^ (k / N) * z)) ∧
      ∃! y : BK K, ∀ r : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∃ z : CK K,
        ∑ k ∈ Finset.range n, inK K (PowerSeries.coeff k (LTLog.log ↥K.1 hπ hf)) * toB K (ofA K x) ^ k - y =
          toB K ((l : CK K) ^ r * z) := by sorry
