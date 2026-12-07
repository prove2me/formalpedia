-- Prove2me | Theorems.hex_29.hex_84.Thm_UpperTheory_Gal_Lim_exists_trace_limit
-- name    : UpperTheory.Gal.Lim.exists_trace_limit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:40:30.591355+00:00
-- url     : https://prove2.me/theorems/29846b6b-b820-5339-95e6-c921205f6af2
-- title:
--   Lim: exists trace limit
-- statement:
--   The Lim construction uses the exists trace limit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TraceLimits/ExistsTraceLimit.lean#L15-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TraceLimits/ExistsTraceLimit.lean#L15-L169

import Definitions.hex_33.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ApartAllEmpty
import Definitions.hex_85.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RegPolOfRepOf
import Definitions.hex_40.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_Imports
import Definitions.hex_a7.hex_a5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__ArthurClozelStrongTC_7c0088e0946a8312
import Definitions.hex_03.hex_5e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TraceLimits_ExistsTraceLimit
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.Published GlobalTheory.AboveL GlobalTheory.CongL
open Filter Topology
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Lim

theorem UpperTheory.Gal.Lim.exists_trace_limit : ∀ (l : ℕ) [Fact l.Prime] (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] (a : ℕ) (J I : Type) (x : J → Γ) (θ : J → PadicAlgCl l) (L : IntermediateField ℚ_[l] (PadicAlgCl l)), FiniteDimensional ℚ_[l] L → (∀ j, θ j ∈ L) → ∀ (ρ : I → (Γ →* GL (Fin a) (PadicAlgCl l))) (η : I → J → PadicAlgCl l) (D : I → Set J), (∀ i, Continuous (ρ i)) → (∀ i, ∀ j ∈ D i, η i j = trc (ρ i) (x j)) → (∀ s : Finset I, Dense (x '' ⋂ i ∈ s, D i)) → PolyApprox θ (Set.range η) → ∃ t : Γ → PadicAlgCl l, (∀ g, t g ∈ L) ∧ (∀ (F : Finset I) (c : I → PadicAlgCl l) (ε : ℝ), (∀ P : MvPolynomial J ℤ, ‖MvPolynomial.aeval θ P - ∑ i ∈ F, c i * MvPolynomial.aeval (η i) P‖ ≤ ε) → ∀ g, ‖t g - ∑ i ∈ F, c i * trc (ρ i) g‖ ≤ ε) ∧ ∀ A : Set I, PolyApprox θ (η '' A) → PolyApprox t ((fun i => trc (ρ i)) '' A) ∧ ∀ j, (∀ i ∈ A, j ∈ D i) → t (x j) = θ j := by sorry
