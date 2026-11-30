-- Prove2me | Theorems.hex_0b.hex_27.Thm_GlobalTheory_CxUnfold_OrbitSumGen_ptsToOrbit_eq
-- name    : GlobalTheory.CxUnfold.OrbitSumGen.ptsToOrbit_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:07:20.873996+00:00
-- url     : https://prove2.me/theorems/0b273bd6-dfbf-4372-b389-235a955db869
-- title:
--   Orbit Sum Gen: pts To Orbit eq
-- statement:
--   The Orbit Sum Gen construction uses the pts To Orbit eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitalSumAtPlaceDecomposition.lean#L109-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitalSumAtPlaceDecomposition.lean#L109-L111

import Mathlib
import Definitions.hex_5b.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinpolyIrreducibleNatDegreeOfRankOne
import Definitions.hex_ae.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToVInjective
import Definitions.hex_f7.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianPositivityInvariant
import Definitions.hex_f4.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairWeightInvariantFormGroupConj
import Definitions.hex_28.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalSumAtPlaceDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.CxUnfold GlobalTheory.CxUnfold.OrbitSumGen
variable {p : ℕ} [Fact p.Prime] (G : HTGroup p) (v : InfinitePlace G.F) (β : G.Cˣ) (x : (AfP p ⊗[ℚ] G.C)ˣ)
  (t : (AfP p)ˣ) (hx : Triv G (AfP p) β x t) (Kf : Subgroup G.GAf) (K' : Subgroup (Gr G 1))
variable {G v β}
variable (G v β)

theorem GlobalTheory.CxUnfold.OrbitSumGen.ptsToOrbit_eq (q : Pts G v β x t hx Kf K') :
    ptsToOrbit G v β x t hx Kf K' q = Quotient.mk _ (pairOfDat G v β x t hx Kf K' (Quot.out q)) := by sorry
