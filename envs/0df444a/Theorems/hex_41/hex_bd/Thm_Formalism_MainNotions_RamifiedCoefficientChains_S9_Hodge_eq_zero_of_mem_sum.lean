-- Prove2me | Theorems.hex_41.hex_bd.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_Hodge_eq_zero_of_mem_sum
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.S9.Hodge.eq_zero_of_mem_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:36:14.513073+00:00
-- url     : https://prove2.me/theorems/41bd39ce-d9d4-54e2-9bc7-a135fceb364a
-- title:
--   Hodge: eq zero of mem sum
-- statement:
--   The Hodge construction uses the eq zero of mem sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/EqZeroOfMemSum.lean#L29-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/EqZeroOfMemSum.lean#L29-L67

import Mathlib
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Definitions.hex_4c.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMultVNonneg
import Definitions.hex_38.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqZeroOfMemSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.Hodge
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V)

theorem Formalism.MainNotions.RamifiedCoefficientChains.S9.Hodge.eq_zero_of_mem_sum (τ : K →ₐ[Qp] LL) :
    ∀ (s : Finset (K →ₐ[Qp] LL)), τ ∉ s → ∀ y ∈ DdRE PD ρ τ,
      y ∈ ⨆ τ' ∈ s, DdRE PD ρ τ' → y = 0 := by sorry
