-- Prove2me | Theorems.hex_04.hex_01.Thm_Formalism_MainNotions_Gaps_MI_std_class
-- name    : Formalism.MainNotions.Gaps.MI.std_class
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:02:05.306549+00:00
-- url     : https://prove2.me/theorems/0401f195-0556-51cf-abb7-d720ee99103b
-- title:
--   MI: std class
-- statement:
--   The MI construction uses the std class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/MassIntegralClass.lean#L83-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/MassIntegralClass.lean#L83-L106

import Definitions.hex_ff.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralStmt
import Definitions.hex_4d.hex_de.Def_Formalism_ThetaLiftIndependence_ThetaOrbitSums_ClassRepsDefinite
import Definitions.hex_df.hex_21.Def_Formalism_HermitianLattices_HermitianLatticesProofs_MassBasic
import Definitions.hex_40.hex_22.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.MI
open Formalism.MainNotions.Inhab Formalism.BasicNotions Formalism.MainNotions.StandardLattice
variable (K : Type) [Field K] [NumberField K] [StarRing K]
variable (hc : ∀ (φ : K →+* ℂ) (a : K), φ (star a) = starRingEnd ℂ (φ a))
include hc

theorem Formalism.MainNotions.Gaps.MI.std_class (n : ℕ) :
    (∃ s, Formalism.ThetaLiftIndependence.IsClassReps (stdForm K n) (stdLat K n) s) ∧
    (∀ s, Formalism.ThetaLiftIndependence.IsClassReps (stdForm K n) (stdLat K n) s →
      Formalism.HermitianLatticesTheory.mass (stdForm K n) (stdLat K n) =
        ∑ M ∈ s, ((Nat.card (Formalism.ThetaLiftIndependence.autL (stdForm K n) M) : ℕ) : ℝ)⁻¹) ∧
    (∀ M ∈ Formalism.HermitianLatticesTheory.genus (stdForm K n) (stdLat K n),
      0 < Nat.card (Formalism.ThetaLiftIndependence.autL (stdForm K n) M)) ∧
    0 < Formalism.HermitianLatticesTheory.mass (stdForm K n) (stdLat K n) := by sorry
