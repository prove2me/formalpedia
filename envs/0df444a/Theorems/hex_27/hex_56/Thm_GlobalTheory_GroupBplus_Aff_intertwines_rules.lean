-- Prove2me | Theorems.hex_27.hex_56.Thm_GlobalTheory_GroupBplus_Aff_intertwines_rules
-- name    : GlobalTheory.GroupBplus.Aff.intertwines_rules
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:23:22.950617+00:00
-- url     : https://prove2.me/theorems/27568c4d-9526-559f-b153-f61a8a2a424b
-- title:
--   Aff: intertwines rules
-- statement:
--   The Aff construction uses the intertwines rules property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntertwinesCompAndMul.lean#L25-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntertwinesCompAndMul.lean#L25-L42

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_7a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinesCompAndMul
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
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
variable {p : ℕ} {R : Type} [CommRing R] {A : Over (Sp R)} [GrpObj A] [IsCommMonObj A] {GG : PDivGroup p R}

theorem GlobalTheory.GroupBplus.Aff.intertwines_rules (p : ℕ) (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A] [IsCommMonObj A]
    (GG : PDivGroup p R) (θ : TorsionMap A GG) :
    θ.Intertwines (𝟙 A) (𝟙 GG) ∧
    (∀ (f f' : A ⟶ A) [IsMonHom f] [IsMonHom f'] (g g' : GG ⟶ GG), θ.Intertwines f g → θ.Intertwines f' g' →
      θ.Intertwines (f ≫ f') (g ≫ g')) ∧
    ∀ (f f' : A ⟶ A) [IsMonHom f] [IsMonHom f'] (g g' : GG ⟶ GG), θ.Intertwines f g → θ.Intertwines f' g' →
      θ.Intertwines (f * f') (g + g') := by sorry
