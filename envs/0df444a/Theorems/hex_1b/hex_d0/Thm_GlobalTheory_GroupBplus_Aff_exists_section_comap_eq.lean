-- Prove2me | Theorems.hex_1b.hex_d0.Thm_GlobalTheory_GroupBplus_Aff_exists_section_comap_eq
-- name    : GlobalTheory.GroupBplus.Aff.exists_section_comap_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-17T23:26:59.77827+00:00
-- url     : https://prove2.me/theorems/1bd0b19d-3522-50a0-aa24-76b6a6285a22
-- title:
--   Aff: exists section comap eq
-- statement:
--   The Aff construction uses the exists section comap eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericTypeExtendsAffineNormal.lean#L22-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericTypeExtendsAffineNormal.lean#L22-L61

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_e8.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgHomCompEq
import Definitions.hex_c0.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianTypeExtendsNormalSchemeStatement
import Definitions.hex_fa.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericTypeExtendsAffineNormal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap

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
variable {R A : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [CommRing A] [Algebra R A] [Module.Finite R A]
  [Module.Flat R A]

theorem GlobalTheory.GroupBplus.Aff.exists_section_comap_eq (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] [IsAlgClosed K] (y : Ideal A)
    [y.IsPrime] : ∃ g : A →ₐ[R] R, y = (y.comap (algebraMap R A)).comap (g : A →+* R) := by sorry
