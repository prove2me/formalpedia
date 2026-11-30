-- Prove2me | Theorems.hex_3e.hex_5d.Thm_Formalism_MainNotions_RamifiedCoefficientChains_lengthCount_of_kerChain
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.lengthCount_of_kerChain
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:36:54.879278+00:00
-- url     : https://prove2.me/theorems/3e5dc30d-5d1c-5fd6-bd1a-995cd6245cca
-- title:
--   Ramified Coefficient Chains: length Count of ker Chain
-- statement:
--   The Ramified Coefficient Chains construction uses the length Count of ker Chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LatticeFiniteCohomologyGeneratorBound.lean#L119-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LatticeFiniteCohomologyGeneratorBound.lean#L119-L137

import Mathlib
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Definitions.hex_61.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalTheoryWindows
import Definitions.hex_86.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeFiniteCohomologyGeneratorBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}

theorem Formalism.MainNotions.RamifiedCoefficientChains.lengthCount_of_kerChain [IsDomain O] [IsPrincipalIdealRing O] {T₁ T₂ : LocLat G Qp LL O}
    (F : LatHom T₁.L T₂.L) (FF : Type) [AddCommGroup FF] [Module O FF] [Module.Free O FF]
    [Module.Finite O FF] (g : FF →ₗ[O] ↥(latticeFiniteCocycles PD T₂.L))
    (hg : ∀ z : ↥(latticeFiniteCocycles PD T₂.L), ∃ x : FF, (z : G → T₂.V) - (g x : G → T₂.V) ∈ latticeCoboundaries T₂.L)
    (n r m : ℕ) (c : ℝ) (e : ℕ) (hr : Module.finrank O FF ≤ (n + 1) * r)
    (h : KerChain PD F g n m c e) : MassData PD F n r m c e := by sorry
