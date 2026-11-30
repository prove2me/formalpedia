-- Prove2me | Theorems.hex_11.hex_d6.Thm_GlobalTheory_Pass_FinDesc_main
-- name    : GlobalTheory.Pass.FinDesc.main
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T19:01:44.034823+00:00
-- url     : https://prove2.me/theorems/11d66b22-9113-59a2-9263-546ab7cb635a
-- title:
--   Fin Desc: main
-- statement:
--   The Fin Desc construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SplitOfClosure.lean#L343-L359
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SplitOfClosure.lean#L343-L359

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_2f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CentralIdemCoeff
import Definitions.hex_c5.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitOfClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Pass GlobalTheory.Pass.FinDesc
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open Polynomial Module TensorProduct GlobalTheory.Pass

theorem GlobalTheory.Pass.FinDesc.main : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (K K' LL : FinExt l) (h : K.1 ≤ K'.1), (GKin h).Normal → (GKin h).FiniteIndex → (∀ (A₀ A₁ A₂ : GRep ↥(GK K') ℚ_[l] ↥LL.1 ↥(OL LL)) (ι : A₀.V →ₗ[↥LL.1] A₁.V) (π : A₁.V →ₗ[↥LL.1] A₂.V), (∀ g x, ι (A₀.ρ g x) = A₁.ρ g (ι x)) → (∀ g x, π (A₁.ρ g x) = A₂.ρ g (π x)) → Function.Injective ι → Function.Surjective π → LinearMap.range ι = LinearMap.ker π → IsCrys (P.PD K') A₁.ρ → IsCrys (P.PD K') A₀.ρ ∧ IsCrys (P.PD K') A₂.ρ) → ∀ (A W : GRep ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (j : W.V →ₗ[↥LL.1] A.V), Function.Injective j → (∀ g v, j (W.ρ g v) = A.ρ g (j v)) → IsCrys (P.PD K') (A.ρ.comp (Subgroup.inclusion (GK_le h))) → ∀ (x : A.V) (f : ↥(GK K) → W.V), (∀ g, j (f g) = A.ρ g x - x) → f ∈ finiteCocycles (P.PD K) W.ρ := by sorry
