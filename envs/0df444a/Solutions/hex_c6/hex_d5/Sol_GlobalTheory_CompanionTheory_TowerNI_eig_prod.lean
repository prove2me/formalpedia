-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowerNI.eig_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:19:28.798505+00:00
-- url     : https://prove2.me/submissions/70ec7897-b032-4cc7-9c75-a9205b548c9c

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_90.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordMem
import Definitions.hex_5a.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubMemSpanOfEtale
import Definitions.hex_33.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubSubSmulEqZeroOfSmulEqZero
import Definitions.hex_5d.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExtendedDividedPowers
import Definitions.hex_d2.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UZeroApplySelf
import Definitions.hex_0c.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatCastIsUnit
import Definitions.hex_55.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLiftToThickening
import Definitions.hex_7f.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversalStatement
import Definitions.hex_35.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpsilonCyclotomicElementPropertiesStatement
import Definitions.hex_57.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootExtensionLiftStatement
import Definitions.hex_bd.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemMapBasis
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_CompanionTheory_TowerNI_root_eig
import Theorems.hex_05.hex_ca.Thm_CrystallineSemistableComparison_PAlg_mapAcr_toAcr
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_fc.hex_bf.Thm_GroundTheory_PAdicHodge_AInf_map_teichmuller


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowerNI
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.TowerNI
theorem _root_.solution (A : PAlg l) (ε : Eps l) (n : ℕ) (f : A ⟶ A) {d : ℕ} (c : Fin d → ℕ → A.A)
    (hc : ∀ k m, c k (m + 1) ^ l = c k m) (g : Fin d → ℕ)
    (h0 : ∀ j, PAlg.Hom.f f (c j 0) = A.s (ε.e 0) ^ (g j) * c j 0) (m : ℕ) (cc : Fin d → ℕ) :
    mapAcr f n (∏ k, A.toAcr n (WittVector.teichmuller l (c k m)) ^ cc k) =
      A.cris n (∏ k, ε.qk m ^ (g k * cc k)) * ∏ k, A.toAcr n (WittVector.teichmuller l (c k m)) ^ cc k := by
  rw [map_prod, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hr := root_eig A f (fun m => A.s (ε.e m) ^ g k) (c k) (fun m => by
      show (A.s (ε.e (m + 1)) ^ g k) ^ l = A.s (ε.e m) ^ g k
      rw [pow_right_comm, ← map_pow, ← Units.val_pow_eq_pow_val, ε.succ]) (hc k) (h0 k) m
  rw [map_pow, map_pow, mapAcr_toAcr, mapW, WittVector.map_teichmuller, hr, map_mul, map_mul, map_pow, map_pow,
    Eps.cris_qk, pow_mul, ← mul_pow]
end GlobalTheory.CompanionTheory.TowerNI
