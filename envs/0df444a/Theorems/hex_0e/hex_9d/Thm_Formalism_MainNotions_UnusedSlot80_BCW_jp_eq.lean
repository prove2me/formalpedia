-- Prove2me | Theorems.hex_0e.hex_9d.Thm_Formalism_MainNotions_UnusedSlot80_BCW_jp_eq
-- name    : Formalism.MainNotions.UnusedSlot80.BCW.jp_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:59:17.751035+00:00
-- url     : https://prove2.me/theorems/0e9d74a9-290e-4836-b07f-4e1863cc1777
-- title:
--   BCW: jp eq
-- statement:
--   The BCW construction uses the jp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LengthRestrictNat.lean#L267-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LengthRestrictNat.lean#L267-L272

import Definitions.hex_f9.hex_be.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangeMapMemLattice
import Definitions.hex_e2.hex_00.Def_Formalism_SharpRestriction_LevelLetterCocycles_LengthRestrictNat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.BCW
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL LL' : Type} [Field LL] [Field LL']
    [Algebra Qp LL] [Algebra Qp LL'] [Algebra LL LL'] [IsScalarTower Qp LL LL']
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]

theorem Formalism.MainNotions.UnusedSlot80.BCW.jp_eq {V₂ : Type} [AddCommGroup V₂] [Module LL V₂] (f : V →ₗ[LL] V₂)
    (ρ₂ : Representation LL G V₂) (g : G) (a : V) (t : V₂) :
    bf (LL' := LL') f ((1 : LL') ⊗ₜ[LL] a) +
        (bρ LL' ρ₂ g ((1 : LL') ⊗ₜ[LL] t) - (1 : LL') ⊗ₜ[LL] t) =
      (1 : LL') ⊗ₜ[LL] (f a + (ρ₂ g t - t)) := by sorry
