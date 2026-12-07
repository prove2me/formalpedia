-- Prove2me | Theorems.hex_35.hex_ca.Thm_GlobalTheory_CompanionTheory_GAMajInj_exists_nx_mul
-- name    : GlobalTheory.CompanionTheory.GAMajInj.exists_nx_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:40.98759+00:00
-- url     : https://prove2.me/theorems/35cab764-5c84-54cd-8101-44d21afe99cb
-- title:
--   GAMaj Inj: exists nx mul
-- statement:
--   The GAMaj Inj construction uses the exists nx mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RatDoubleCosetEqOfRowDet.lean#L11-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RatDoubleCosetEqOfRowDet.lean#L11-L46

import Definitions.hex_29.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_cf.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatDoubleCosetEqOfRowDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.GA
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GAMajInj

theorem GlobalTheory.CompanionTheory.GAMajInj.exists_nx_mul (g g' : GL (Fin 2) ℚ)
    (h0 : (g : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = (g' : Matrix (Fin 2) (Fin 2) ℚ) 1 0)
    (h1 : (g : Matrix (Fin 2) (Fin 2) ℚ) 1 1 = (g' : Matrix (Fin 2) (Fin 2) ℚ) 1 1)
    (hd : (g : Matrix (Fin 2) (Fin 2) ℚ).det = (g' : Matrix (Fin 2) (Fin 2) ℚ).det) :
    ∃ x : ℚ, nx (Multiplicative.ofAdd x) * g = g' := by sorry
