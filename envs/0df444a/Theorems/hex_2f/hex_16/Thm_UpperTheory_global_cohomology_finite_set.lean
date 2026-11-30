-- Prove2me | Theorems.hex_2f.hex_16.Thm_UpperTheory_global_cohomology_finite_set
-- name    : UpperTheory.global_cohomology_finite_set
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:26:05.901985+00:00
-- url     : https://prove2.me/theorems/2f16aa20-0b21-502e-a5c9-1a58baec9e73
-- title:
--   Upper Theory: global cohomology finite set
-- statement:
--   The Upper Theory construction uses the global cohomology finite set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/GlobalCohomologyFiniteSet.lean#L34-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/GlobalCohomologyFiniteSet.lean#L34-L64

import Definitions.hex_8e.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsHostFrame
import Definitions.hex_c6.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNormalised_a407f4592f87c8cd
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_79.hex_f3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_GlobalCohomologyFiniteSet
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia Module

theorem UpperTheory.global_cohomology_finite_set :
    GlobalTheory.Published.PoitouTateNormalised → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (k M : Type) [Field k] [Finite k] [CharP k l] [AddCommGroup M] [Module k M] [Finite M] [TopologicalSpace M] [DiscreteTopology M] (S : Finset Pl) (A : S → ValuationSubring Ω) (ρ : Representation k (Gam Ω S) M),
                 ContainsAbove S l → (∀ v, Formalism.ConjugateSelfDual.IsPlaceOver (A v) v.1) → ContAction ρ →
                 (∃ (σ : Formalism.ConjugateSelfDual.G ℚ Ω) (a : k) (n : ℕ), (∀ m, ρ (toGS Ω _ σ) m = a • m) ∧ (n : ZMod (l ^ 1)) = (cycMod ℚ Ω l 1 σ : (ZMod (l ^ 1))ˣ) ∧ a ≠ (n : k)) →
                 ∀ κ : ∀ v : S, Z2 (ρ.comp ((toGS Ω _).comp (Dec (F := ℚ) (A v)).subtype) : Representation k (Dec (F := ℚ) (A v)) M), ∃ z : Z2 ρ, ∀ v : S,
                   (fun p : Dec (F := ℚ) (A v) × Dec (F := ℚ) (A v) => z.1 (toGS Ω _ p.1.1, toGS Ω _ p.2.1)) - (κ v).1 ∈
                     B2 (ρ.comp ((toGS Ω _).comp (Dec (F := ℚ) (A v)).subtype) : Representation k (Dec (F := ℚ) (A v)) M) := by sorry
