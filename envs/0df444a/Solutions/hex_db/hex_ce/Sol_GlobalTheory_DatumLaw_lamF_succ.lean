-- Prove2me | solution 1 for GlobalTheory.DatumLaw.lamF_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:10:12.713157+00:00
-- url     : https://prove2.me/submissions/41ca6b9a-d868-4f12-85b1-54e99c29b6e1

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_62.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRowFrame
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TwU
noncomputable section
open GlobalTheory GlobalTheory.DatumLaw
open Loc LocE
variable {κ : Type} [CommRing κ]
variable {k rS r t a : ℕ} {A B C : ℕ → ℕ → κ}
variable {K : Type} [Field K]
namespace GlobalTheory.DatumLaw
theorem _root_.solution (ψ : AddChar κ K) (χ : ℕ → κˣ →* Kˣ) (j : ℕ) (A : ℕ → ℕ → κ) :
    lamF ψ χ k r t (j + 1) A = lamF ψ χ k r t j A * ext0 (χ j) (dB A (r + j * t) t) := by
  unfold lamF
  rw [Finset.prod_range_succ, mul_assoc]
end GlobalTheory.DatumLaw
