-- Prove2me | Theorems.hex_3f.hex_1e.Thm_Formalism_MainNotions_DeltaInvariantLattices_wach_gamma_stable_first
-- name    : Formalism.MainNotions.DeltaInvariantLattices.wach_gamma_stable_first
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:53:36.351577+00:00
-- url     : https://prove2.me/theorems/3f1ea3bf-149a-5642-88d4-a18cafbf28d1
-- title:
--   Delta Invariant Lattices: wach gamma stable first
-- statement:
--   The Delta Invariant Lattices construction uses the wach gamma stable first property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DeltaInvariantLattices.lean#L405-L411
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DeltaInvariantLattices.lean#L405-L411

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DeltaInvariantLattices
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations PowerSeries Module TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n)
variable (Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop)

theorem Formalism.MainNotions.DeltaInvariantLattices.wach_gamma_stable_first (T : LocLat G Qp LL O) :
    (∀ g, ∀ x ∈ W.N T, W.γD T g x ∈ W.N T) ∧
      (∀ g, ∀ x ∈ W.N T, W.γD T g x - x ∈ (aN W) T letπ) := by sorry
