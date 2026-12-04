-- Prove2me | solution 1 for GlobalTheory.CharValCompare.partD_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:12:13.359485+00:00
-- url     : https://prove2.me/submissions/94c81021-dfe6-4e8c-b6e1-20744883670e

import Mathlib
import Definitions.hex_16.hex_7e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ScalarCharacterTwist
import Definitions.hex_96.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_CharacterValuation
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_94.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LiesOverSpanOfNatCastMemHeightOne
import Definitions.hex_55.hex_44.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExpNegOneLtOne
import Definitions.hex_22.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormOneDetIdealTransportedLattice
import Theorems.hex_58.hex_35.Thm_GlobalTheory_CharValCompare_chiDet_ne_zero
import Theorems.hex_33.hex_a6.Thm_P2M_GlobalTheory_CharValCompare_sig_chiDet__2e04e3e67ea2
import Theorems.hex_25.hex_af.Thm_GlobalTheory_CharValCompare_rhoJ_eq
import Theorems.hex_63.hex_4e.Thm_P2M_GlobalTheory_CharValCompare_rhoJ__eq_c0823d2fb782

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.CharValCompare
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.IndefiniteRowSideFullHecke
variable {D : D7} {Z : Dat} {s : Seam D Z.X} {χ : TaylorLogMetric.IdE D → ℂ}
  {sel : HeightOneSpectrum (𝓞 Z.X.F) → HeightOneSpectrum (𝓞 Z.X.E)} {S : Set ℕ}
  {mu : Tup Z.X.F Z.X.E Z.X.K S} {cst : LocCst Z.X (rowSG Z.Pr sel mu)}
namespace GlobalTheory.CharValCompare
theorem _root_.solution (hs : s.Ok) (hχ : TaylorLogMetric.IsChi D χ) (hK : CharacterValuation.ChiInK s χ) :
    (∀ i : Fin Z.R.m, CharacterValuation.PartD Z s χ sel mu cst i.1) ↔ ScalarCharacterTwist.PartD s χ sel mu cst := by
  refine forall_congr' fun i => forall₃_congr fun n N fr => forall₂_congr fun hN _ => ?_
  rw [rhoJ_eq hs hK _ hN, rhoJ'_eq hs hK _ hN, sig_chiDet' hs hK hN, ← map_mul, ← map_zpow₀, s.σ₀.injective.eq_iff]
  exact and_iff_right (chiDet_ne_zero hs hχ hK hN)
end GlobalTheory.CharValCompare
