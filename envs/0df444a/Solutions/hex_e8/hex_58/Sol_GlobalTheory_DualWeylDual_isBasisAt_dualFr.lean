-- Prove2me | solution 1 for GlobalTheory.DualWeylDual.isBasisAt_dualFr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:04:58.782255+00:00
-- url     : https://prove2.me/submissions/8f1f7f0c-bb70-495a-9b82-fc66a8112b75

import Mathlib
import Definitions.hex_5d.hex_55.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUnitaryMulTriangular
import Definitions.hex_51.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSmulMemOfLeLocP
import Theorems.hex_f4.hex_d2.Thm_GlobalTheory_DualWeylDual_localization_dualFr_le
import Theorems.hex_f9.hex_95.Thm_GlobalTheory_DualWeylDual_dualFr_colLat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.DualWeyl MvPolynomial NumberField IsDedekindDomain
open Formalism.L2.DIV (colLat IsBasisAt dualFr)
open Formalism.HermitianLatticesTheory (localization₂)
open scoped Matrix
open GlobalTheory GlobalTheory.DualWeylDual
variable {K : Type} [Field K] {N : ℕ}
namespace GlobalTheory.DualWeylDual
theorem _root_.solution (w : HeightOneSpectrum (𝓞 K)) {L : Submodule (𝓞 K) (Fin N → K)} (hL : L.FG)
    {B : GL (Fin N) K} (hB : IsBasisAt w L B) : IsBasisAt w (dualFr L) (Formalism.BasicNotions.inside₂ K N B) := by
  unfold IsBasisAt at hB ⊢
  rw [← dualFr_colLat]
  exact le_antisymm (localization_dualFr_le w (Submodule.fg_span (Set.finite_range _)) hB.ge) (localization_dualFr_le w hL hB.le)
end GlobalTheory.DualWeylDual
