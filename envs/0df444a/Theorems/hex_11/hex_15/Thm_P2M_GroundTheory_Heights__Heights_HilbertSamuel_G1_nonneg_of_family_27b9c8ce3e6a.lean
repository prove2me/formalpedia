-- Prove2me | Theorems.hex_11.hex_15.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_G1_nonneg_of_family_27b9c8ce3e6a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_G1_nonneg_of_family_27b9c8ce3e6a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:22:14.140128+00:00
-- url     : https://prove2.me/theorems/111546c3-f66b-523b-ab8e-15bdb63a8006
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel G1 nonneg of family 27b9c8ce3e6a: P2 M Ground Theory Heights  Heights Hilbert Samuel G1 nonneg of family 27b9c8ce3e6a
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel G1 nonneg of family 27b9c8ce3e6a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel G1 nonneg of family 27b9c8ce3e6a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/InverseDerivativeContinuity.lean#L145-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/InverseDerivativeContinuity.lean#L145-L179

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_37.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ArithVarZero
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_06.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterOsgood
import Definitions.hex_6d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ADensStC
import Definitions.hex_2c.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_InverseDerivativeContinuity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology MeasureTheory
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.G1
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_G1_nonneg_of_family_27b9c8ce3e6a (I : Ideal (MRing ι) → (n : ℕ) → (Fin n → HermLine ι) → ℝ)
    (hI : IsIntersectionFamily I) (a : K → ℕ) (A : HermLine ι) (hA : A.a = fun k => (a k : ℤ))
    (P0 : Ideal (MRing ι)) (n : ℕ) :
    ∀ P : Ideal (MRing ι), IsArithVar P n → P0 ≤ P → IsSemipositiveRel P0 P A →
      MonomialsBounded P A a → 0 ≤ I P n (fun _ => A) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«G1».«nonneg_of_family» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_G1_nonneg_of_family_27b9c8ce3e6a
