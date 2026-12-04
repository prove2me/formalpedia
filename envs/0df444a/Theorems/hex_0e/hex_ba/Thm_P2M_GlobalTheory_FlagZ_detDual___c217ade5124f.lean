-- Prove2me | Theorems.hex_0e.hex_ba.Thm_P2M_GlobalTheory_FlagZ_detDual___c217ade5124f
-- name    : P2M_GlobalTheory_FlagZ_detDual___c217ade5124f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:27:49.255484+00:00
-- url     : https://prove2.me/theorems/0eba1b71-3aa8-5609-ad83-63f12b3024ed
-- title:
--   P2 M Global Theory Flag Z det Dual   c217ade5124f: P2 M Global Theory Flag Z det Dual   c217ade5124f
-- statement:
--   The P2 M Global Theory Flag Z det Dual   c217ade5124f construction uses the P2 M Global Theory Flag Z det Dual   c217ade5124f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NormSqColGrLineOfOrthogonal.lean#L312-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NormSqColGrLineOfOrthogonal.lean#L312-L320

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_f5.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_5a.hex_55.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_FlatImageOfOverFractionFieldOfValuationRing
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_7c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_MulConjTransposeEqOneOfOrthonormal
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic
open GlobalTheory GlobalTheory.FlagZ
variable {ι κ : Type} [Fintype ι] [Finite κ] {N : ℕ} (a : κ → ι) (l : κ → Fin (N + 1))
  {A B : Type} [CommRing A] [CommRing B]

theorem P2M_GlobalTheory_FlagZ_detDual___c217ade5124f (σ : ℤ →+* ℂ) (g : ι → GL (Fin N) ℂ) (k : κ) (I : Rows N (l k))
    (hI : minor (g (a k)).1 (l k) I ≠ 0) :
    ((detDual a l k).φ σ).φ (frameIdx a l k I) (cxPt a l σ g) =
      Real.log (volSq (g (a k)).1 (l k) / ‖minor (g (a k)).1 (l k) I‖ ^ 2) := by sorry

alias «GlobalTheory».«FlagZ».«detDual_φ» := P2M_GlobalTheory_FlagZ_detDual___c217ade5124f
