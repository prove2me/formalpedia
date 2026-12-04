-- Prove2me | Theorems.hex_1e.hex_d6.Thm_UpperTheory_V_Loc_admissible_of_bilinear_openSubgroup_galois
-- name    : UpperTheory.V.Loc.admissible_of_bilinear_openSubgroup_galois
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:23:01.826377+00:00
-- url     : https://prove2.me/theorems/1ed681f9-824a-5f89-a9d2-47e95d443a84
-- title:
--   Loc: admissible of bilinear open Subgroup galois
-- statement:
--   The Loc construction uses the admissible of bilinear open Subgroup galois property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/AdmBilin.lean#L214-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/AdmBilin.lean#L214-L264

import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_b1.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_OpenField
import Definitions.hex_c1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineFormalismOfRegular
import Definitions.hex_83.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisRegularOfTensorInjStatement
import Definitions.hex_13.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgClosureTensorBcrisToBdRInjectiveStatement
import Definitions.hex_dc.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RatioInvariantInK0
import Definitions.hex_e3.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AdmBilin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal TensorProduct Module UpperTheory.V.Loc Topology

theorem UpperTheory.V.Loc.admissible_of_bilinear_openSubgroup_galois :
    ∀ {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (φ : G →* GQ l) (hφ : IsOpenEmbedding φ) {A : Type} [CommRing A] [Algebra ℚ_[l] A] {V : Type} [AddCommGroup V] [Module A V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] A V] [FiniteDimensional ℚ_[l] V] [TopologicalSpace V] [IsModuleTopology ℚ_[l] V] [IsTopologicalAddGroup V] [ContinuousConstSMul A V] {V' : Type} [AddCommGroup V'] [Module A V'] [Module ℚ_[l] V'] [IsScalarTower ℚ_[l] A V'] [FiniteDimensional ℚ_[l] V'] [TopologicalSpace V'] [IsModuleTopology ℚ_[l] V'] [IsTopologicalAddGroup V'] [ContinuousConstSMul A V'] {W : Type} [AddCommGroup W] [Module A W] [Module ℚ_[l] W] [IsScalarTower ℚ_[l] A W] [FiniteDimensional ℚ_[l] W] [TopologicalSpace W] [IsModuleTopology ℚ_[l] W] [IsTopologicalAddGroup W] [ContinuousConstSMul A W] (ρ : Representation A G V) (ρ' : Representation A G V') (π : Representation A G W), ContAction ρ → ContAction ρ' → ContAction π → ∀ b : V →ₗ[ℚ_[l]] V' →ₗ[ℚ_[l]] W, (∀ g x y, b (ρ g x) (ρ' g y) = π g (b x y)) → Submodule.span ℚ_[l] (Set.range fun p : V × V' => b p.1 p.2) = ⊤ → (IsCr φ ρ → IsCr φ ρ' → IsCr φ π) ∧ (IsDr φ ρ → IsDr φ ρ' → IsDr φ π) := by sorry
