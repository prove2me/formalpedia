-- Prove2me | Theorems.hex_0a.hex_4a.Thm_GlobalTheory_Et_H0_yonedaAdd_naturality_left
-- name    : GlobalTheory.Et.H0.yonedaAdd_naturality_left
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:50:30.201741+00:00
-- url     : https://prove2.me/theorems/0a4a7db3-dc4b-5071-a0b8-43af417bea5a
-- title:
--   H0: yoneda Add naturality left
-- statement:
--   The H0 construction uses the yoneda Add naturality left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/YonedaAddNaturalityLeft.lean#L54-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/YonedaAddNaturalityLeft.lean#L54-L61

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_bc.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_YonedaAddNaturalityLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.Et
open GlobalTheory GlobalTheory.Et GlobalTheory.Et.H0
variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

theorem GlobalTheory.Et.H0.yonedaAdd_naturality_left {X Y : Scheme.{0}} (f : X ⟶ Y) (P : Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} R))
    (g : uliftYoneda.{1}.obj Y ⋙ ModuleCat.free (ULift.{1} R) ⟶ P) :
    yonedaAdd R X P (Functor.whiskerRight (uliftYoneda.{1}.map f) (ModuleCat.free (ULift.{1} R)) ≫ g) =
      P.map f.op (yonedaAdd R Y P g) := by sorry
