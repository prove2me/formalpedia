-- Prove2me | Theorems.hex_1c.hex_15.Thm_GlobalTheory_CompanionTheory_LatOKElem_exists_root
-- name    : GlobalTheory.CompanionTheory.LatOKElem.exists_root
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:21:06.957372+00:00
-- url     : https://prove2.me/theorems/1c1592f3-6bb2-50db-a0dd-af4e5a5376a4
-- title:
--   Lat OKElem: exists root
-- statement:
--   The Lat OKElem construction uses the exists root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegerMemLatticeSubBound.lean#L34-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegerMemLatticeSubBound.lean#L34-L45

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_9a.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegerMemLatticeSubBound
import Theorems.hex_8d.hex_57.Thm_GlobalTheory_CompanionTheory_TensOne_hv
import Theorems.hex_2d.hex_f3.Thm_GlobalTheory_CompanionTheory_UnitRoot_exists_root

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatOKElem
variable {R : Type*} [CommRing R]

theorem GlobalTheory.CompanionTheory.LatOKElem.exists_root (E : R[X]) (a T y v e w : R) (m : ℕ) (hy : y ^ m = 0)
    (hv : E.derivative.eval a * v = T * (1 + T * y * w))
    (hE : E.eval a = T ^ 2 * y * e) :
    ∃ z : R, E.eval (a + T * y * z) = 0 := by sorry
