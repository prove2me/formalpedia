-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ContUniv.stage_ind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T03:11:12.816214+00:00
-- url     : https://prove2.me/submissions/f57b365c-ca20-4ff6-ab30-beb23c5505ff

import Definitions.hex_48.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLimHom
import Definitions.hex_35.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpsilonCyclotomicElementPropertiesStatement
import Definitions.hex_31.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsContinuousEpsilonPowerStatement
import Definitions.hex_d4.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SharpEpsilonRootIdempotentSumStatement
import Definitions.hex_e6.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentsUniqueForEpsilonRootStatement
import Definitions.hex_5d.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentsCoarsenToLowerLevelStatement
import Definitions.hex_83.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousAlgebraUniversalProperty
import Theorems.hex_c6.hex_ac.Thm_GlobalTheory_CompanionTheory_ContUniv_toZModPow_rep_of_le
import Theorems.hex_7e.hex_ea.Thm_GlobalTheory_CompanionTheory_ContUniv_stage_apply
import Theorems.hex_af.hex_aa.Thm_GlobalTheory_CompanionTheory_ContUniv_ev_ind
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContUniv
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.ContUniv
theorem _root_.solution {A t : PAlg l} (φ : A ⟶ t) (e : ∀ m : ℕ, ZMod (l ^ m) → t.A)
    (he : ∀ m, CompleteOrthogonalIdempotents (e m))
    (hc : ∀ (m n : ℕ) (h : m ≤ n) (c : ZMod (l ^ m)),
      e m c = ∑ c' with ZMod.castHom (pow_dvd_pow l h) (ZMod (l ^ m)) c' = c, e n c')
    {m n : ℕ} (h : m ≤ n) (c : ZMod (l ^ m)) :
    stage (Hom.f φ) (e n) (he n) (ind A m c) = e m c := by
  rw [stage_apply, hc m n h c, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [ev_ind, toZModPow_rep_of_le h]
  split_ifs <;> simp
end GlobalTheory.CompanionTheory.ContUniv
