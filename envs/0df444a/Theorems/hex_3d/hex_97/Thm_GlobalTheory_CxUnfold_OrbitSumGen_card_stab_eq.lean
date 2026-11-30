-- Prove2me | Theorems.hex_3d.hex_97.Thm_GlobalTheory_CxUnfold_OrbitSumGen_card_stab_eq
-- name    : GlobalTheory.CxUnfold.OrbitSumGen.card_stab_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:00:57.188809+00:00
-- url     : https://prove2.me/theorems/3d97f275-ba11-5a1b-85f0-1eac4774380d
-- title:
--   Orbit Sum Gen: card stab eq
-- statement:
--   The Orbit Sum Gen construction uses the card stab eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitalSumAtPlaceDecomposition.lean#L120-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitalSumAtPlaceDecomposition.lean#L120-L128

import Mathlib
import Definitions.hex_5b.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinpolyIrreducibleNatDegreeOfRankOne
import Definitions.hex_ae.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToVInjective
import Definitions.hex_f7.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianPositivityInvariant
import Definitions.hex_f4.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairWeightInvariantFormGroupConj
import Definitions.hex_28.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalSumAtPlaceDecomposition
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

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

theorem GlobalTheory.CxUnfold.OrbitSumGen.card_stab_eq (d : Dat G v β) :
    Nat.card (Stab G v β x t hx Kf K' d) =
      Nat.card (MulAction.stabilizer (grp G β) (pairOfDat G v β x t hx Kf K' d)) := by sorry
