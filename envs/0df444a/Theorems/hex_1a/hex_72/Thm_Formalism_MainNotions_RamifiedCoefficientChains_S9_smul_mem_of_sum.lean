-- Prove2me | Theorems.hex_1a.hex_72.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_smul_mem_of_sum
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.S9.smul_mem_of_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:47:18.552271+00:00
-- url     : https://prove2.me/theorems/1a72661f-77b7-4066-b589-c03c64c78d04
-- title:
--   S9: smul mem of sum
-- statement:
--   The S9 construction uses the smul mem of sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LatticeBoundsOfThreeParts.lean#L294-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LatticeBoundsOfThreeParts.lean#L294-L308

import Mathlib
import Definitions.hex_86.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeFiniteCohomologyGeneratorBound
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}

theorem Formalism.MainNotions.RamifiedCoefficientChains.S9.smul_mem_of_sum {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L) {ι : Type}
    (s : Finset ι) (κ : ι → G → T₂.V) (x : G → T₂.V) (a b : ℕ)
    (hκ : ∀ c ∈ s, ((PD.p : O) ^ a) • κ c ∈ F.ImF PD)
    (hx : ((PD.p : O) ^ b) • x - (∑ c ∈ s, κ c) ∈ latticeCoboundaries T₂.L ∨
      ((PD.p : O) ^ b) • x + (∑ c ∈ s, κ c) ∈ latticeCoboundaries T₂.L) :
    ((PD.p : O) ^ (a + b)) • x ∈ F.ImF PD := by sorry
