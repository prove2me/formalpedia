-- Prove2me | Theorems.hex_3a.hex_a6.Thm_GlobalTheory_GroupBplus_Aff_torsion_mem_open_shrink
-- name    : GlobalTheory.GroupBplus.Aff.torsion_mem_open_shrink
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:22:40.023387+00:00
-- url     : https://prove2.me/theorems/3aa65b8b-d4f9-504c-82f7-02e0c8d59d05
-- title:
--   Aff: torsion mem open shrink
-- statement:
--   The Aff construction uses the torsion mem open shrink property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionMemOpenShrink.lean#L20-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionMemOpenShrink.lean#L20-L39

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_e7.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionMemOpenShrink
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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

theorem GlobalTheory.GroupBplus.Aff.torsion_mem_open_shrink : ∀ (R : Type) [CommRing R] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G] (N : ℕ) (B : Type) [CommRing B] [Algebra R B], ∀ (z : Tors G N B) (W : G.left.Opens) (P : PrimeSpectrum B), Set.range (torsMap (IsScalarTower.toAlgHom R B P.asIdeal.ResidueField) z).1.left ⊆ W → ∃ f : B, f ∉ P.asIdeal ∧ ∀ g : B, f ∣ g → Set.range (torsMap (IsScalarTower.toAlgHom R B (Localization.Away g)) z).1.left ⊆ W := by sorry
