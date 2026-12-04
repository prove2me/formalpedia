-- Prove2me | Theorems.hex_38.hex_15.Thm_Formalism_L2_Ker_lc_brTen_le
-- name    : Formalism.L2.Ker.lc_brTen_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:21:32.78423+00:00
-- url     : https://prove2.me/theorems/3815b06d-9b6b-550c-92a3-194b86425fac
-- title:
--   Ker: lc br Ten le
-- statement:
--   The Ker construction uses the lc br Ten le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LowerTieChain.lean#L283-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LowerTieChain.lean#L283-L304

import Mathlib
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Definitions.hex_39.hex_e7.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_TensorFockHolds
import Definitions.hex_dc.hex_59.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LowerTieChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility Formalism.REAL
open Formalism.BranchingDeterminantCap
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N n : ℕ} (hN : N = n + 1) (l : ι → DomWeight N) (s : ι → DomWeight n)

theorem Formalism.L2.Ker.lc_brTen_le (hI : ∀ τ, Br.Interlace hN (l τ) (s τ)) (hS : ∀ τ, SameShift (l τ) (s τ))
    (p : MvPolynomial (ι × Fin N × Fin N) ℂ) (hp : p ∈ Formalism.MainNotions.product_first_zeroth_parts.CSpan l) :
    (Formalism.MainNotions.product_first_zeroth_parts.nfAll s (Formalism.MainNotions.product_first_zeroth_parts.blk (fun τ => ⇑(brOne ℂ hN (l τ) (s τ))) p)
      (Formalism.MainNotions.product_first_zeroth_parts.blk (fun τ => ⇑(brOne ℂ hN (l τ) (s τ))) p)).re ≤
      (∏ τ, ((cBr hN (l τ) (s τ) : ℤ) : ℝ) ^ 2 * kapBr ℝ hN (l τ) (s τ)) * (Formalism.MainNotions.product_first_zeroth_parts.nfAll l p p).re := by sorry
