-- Prove2me | solution 1 for GlobalTheory.HCChar.weylDisc_ne_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:47:27.940259+00:00
-- url     : https://prove2.me/submissions/6abb7a72-215a-4983-b29b-097dcba6124a

import Mathlib
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_2e.hex_f4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsStandardIndModule
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Matrix Polynomial GlobalTheory.Orb GlobalTheory.OpTrace
open GlobalTheory.AutomorphicL2Unitary (descend LeftInv mk measurable_mk)
open Formalism.REAL (UJ KG muK Jm)
open Formalism.QuantumDeterminants (IsHCParam IsCRepOn)
open Formalism.MainNotions.S (IsURepOn IsIrredOn IsDS UJset)
open GlobalTheory.FlagMeas (IsIsoFlag flagM)
open GlobalTheory.RealInd (IsIrrAdm IsIndModel IndModule Flag groupRep indFun leviOne mats)
open scoped ENNReal NNReal Topology
noncomputable section
open GlobalTheory GlobalTheory.HCChar
variable {n : ℕ}
namespace GlobalTheory.HCChar
theorem _root_.solution {x : Matrix (Fin n) (Fin n) ℂ} (hx : x.det ≠ 0) : weylDisc x ≠ 0 ↔ IsRegSS x := by
  have hn : x.charpoly.natDegree = n := by rw [charpoly_natDegree_eq_dim, Fintype.card_fin]
  have h1 : (derivative x.charpoly).natDegree = n - 1 := by rw [natDegree_derivative, hn]
  have := isUnit_resultant_iff_isCoprime (g := derivative x.charpoly) x.charpoly_monic
  rw [hn, h1, isUnit_iff_ne_zero] at this
  rw [weylDisc, div_ne_zero_iff, this, IsRegSS, separable_def]
  exact and_iff_left (pow_ne_zero _ hx)
end GlobalTheory.HCChar
