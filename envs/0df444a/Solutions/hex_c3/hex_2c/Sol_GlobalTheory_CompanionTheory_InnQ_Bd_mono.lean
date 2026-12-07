-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.InnQ.Bd.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:22:38.610483+00:00
-- url     : https://prove2.me/submissions/fe41d1ef-1373-4a23-9458-383a0b184764

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_0b.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDir
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InnQ
open Ad3.K Ad3.K.LC Ad3.K.LC.C
namespace GlobalTheory.CompanionTheory.InnQ
namespace Bd
theorem _root_.solution {G : Sw} {K n n' : ℕ} {B : ℝ} (h : Bd G K n B) (hn : n' ≤ n) : Bd G K n' B :=
  fun m hm => h m (hm.trans hn)
end Bd
end GlobalTheory.CompanionTheory.InnQ
