-- Prove2me | Theorems.hex_17.hex_94.Thm_GlobalTheory_GroupBplus_Aff_Descent_dualBaseChange_hom_naturality
-- name    : GlobalTheory.GroupBplus.Aff.Descent.dualBaseChange_hom_naturality
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:44:00.369955+00:00
-- url     : https://prove2.me/theorems/179483e1-0e47-53fd-809c-9b93d498be1c
-- title:
--   Descent: dual Base Change hom naturality
-- statement:
--   The Descent construction uses the dual Base Change hom naturality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PelPDivisiblePropertiesExtend.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PelPDivisiblePropertiesExtend.lean#L35-L38

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_b8.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PelPDivisiblePropertiesExtend
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff GlobalTheory.GroupBplus.Aff.Descent
variable {p : ℕ} [Fact p.Prime] {R K : Type} [CommRing R] [CommRing K] [Algebra R K]

theorem GlobalTheory.GroupBplus.Aff.Descent.dualBaseChange_hom_naturality {G H : PDivGroup p R} (f : G ⟶ H) :
    (dualBaseChange K H).hom ≫ PDivGroup.baseChangeMap K (dualHom G H f) =
      dualHom _ _ (PDivGroup.baseChangeMap K f) ≫ (dualBaseChange K G).hom := by sorry
