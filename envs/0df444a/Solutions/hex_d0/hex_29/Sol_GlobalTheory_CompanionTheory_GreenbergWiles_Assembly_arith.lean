-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GreenbergWiles.Assembly.arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:19:01.760856+00:00
-- url     : https://prove2.me/submissions/dfa73ae7-ab57-4d2f-b9b0-ea607c0af8e8

import Mathlib
import Definitions.hex_d5.hex_43.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PairSums_SumPair
import Definitions.hex_46.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SelmerGroupDualExactStatement
import Definitions.hex_13.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDualAll
import Definitions.hex_c5.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GreenbergWilesFormulaStatement
import Definitions.hex_2d.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalEulerPlaces
import Definitions.hex_6e.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaloisCohomologyLocalGlobalDual
import Definitions.hex_fc.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaloisCohomologyLocalizationExactStatement
import Definitions.hex_68.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PiPerpCondEqAnnihilatorSumPair
import Definitions.hex_18.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPrimitiveRootOfIsAlgClosure
import Definitions.hex_0b.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateShafarevichDualityH1Statement
import Definitions.hex_a4.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PoitouTateEulerCharacteristic
import Definitions.hex_01.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardComapMulCardKerMulCardEq
import Definitions.hex_69.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PoitouTateNineTermExactStatement
import Definitions.hex_59.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumLocalDegreesOverLStatement
import Definitions.hex_67.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumPerfectApply
import Definitions.hex_72.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GreenbergWilesOfPoitouTate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Representation Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.Published GlobalTheory.Published.PoitouTate PositivityTheory.S2pt
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GreenbergWiles GlobalTheory.CompanionTheory.GreenbergWiles.Assembly
namespace GlobalTheory.CompanionTheory.GreenbergWiles.Assembly
theorem _root_.solution {a s p1 b h1 lam p2 h2 h0' q0 h0 m arch : ℕ}
    (h4 : a * s * p1 = b * h1 * lam) (h5 : s * p2 = h2 * h0') (h6 : p1 = q0 * p2 * m)
    (h7 : h0 * h2 * m = h1 * arch) (hh1 : 0 < h1) :
    a * h0' * q0 * arch = b * h0 * lam := by
  apply Nat.eq_of_mul_eq_mul_right hh1
  calc a * h0' * q0 * arch * h1 = a * h0' * q0 * (h1 * arch) := by ring
    _ = a * h0' * q0 * (h0 * h2 * m) := by rw [h7]
    _ = h0 * (a * (h2 * h0') * q0 * m) := by ring
    _ = h0 * (a * (s * p2) * q0 * m) := by rw [h5]
    _ = h0 * (a * s * (q0 * p2 * m)) := by ring
    _ = h0 * (a * s * p1) := by rw [h6]
    _ = h0 * (b * h1 * lam) := by rw [h4]
    _ = b * h0 * lam * h1 := by ring
end GlobalTheory.CompanionTheory.GreenbergWiles.Assembly
