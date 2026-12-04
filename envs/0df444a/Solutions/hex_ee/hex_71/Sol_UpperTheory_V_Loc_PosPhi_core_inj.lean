-- Prove2me | solution 1 for UpperTheory.V.Loc.PosPhi.core_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:34:27.156859+00:00
-- url     : https://prove2.me/submissions/e9166326-05db-4f48-82ca-b6b1fae2ecf8

import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_59.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsCrysOfInertia
import Definitions.hex_5a.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_CharFil
import Definitions.hex_b1.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_OpenField
import Definitions.hex_49.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsCrIff
import Definitions.hex_26.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsCrField
import Definitions.hex_2b.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_Z1fMap
import Definitions.hex_6b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoRightExact
import Definitions.hex_9b.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineAndJumps
import Definitions.hex_9f.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSumOfIsCrys
import Definitions.hex_8e.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineBoundsCrystallineDeRhamConcreteRings
import Definitions.hex_d2.hex_06.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PhiMul
import Definitions.hex_1c.hex_87.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsMoreExtra
import Definitions.hex_34.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PosExact
import Theorems.hex_92.hex_6f.Thm_UpperTheory_V_Loc_PosPhi_actC_eq
import Theorems.hex_bb.hex_b9.Thm_UpperTheory_V_Loc_PosPhi_phC_eq
import Theorems.hex_3d.hex_d2.Thm_UpperTheory_V_Loc_PosPhi_exists_fixed
import Theorems.hex_95.hex_4d.Thm_GlobalTheory_BKRightExact_map_actVB
import Theorems.hex_15.hex_42.Thm_GlobalTheory_MemLoc_TiedTheta_actC_eq
import Theorems.hex_1e.hex_b1.Thm_GlobalTheory_UnitLine_exists_fixed
import Theorems.hex_d7.hex_3f.Thm_P2M_GlobalTheory_BKRightExact_map__VB_5ffb1ed7a781


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal TensorProduct Module UpperTheory.V.Loc Topology
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.PosPhi
variable {l : ℕ} [Fact l.Prime] (K : FinExt l)
  {V : Type} [AddCommGroup V] [Module ℚ_[l] V] [FiniteDimensional ℚ_[l] V] [TopologicalSpace V]
  [IsModuleTopology ℚ_[l] V] [IsTopologicalAddGroup V] [ContinuousConstSMul ℚ_[l] V]
  {V' : Type} [AddCommGroup V'] [Module ℚ_[l] V'] [FiniteDimensional ℚ_[l] V'] [TopologicalSpace V']
  [IsModuleTopology ℚ_[l] V'] [IsTopologicalAddGroup V'] [ContinuousConstSMul ℚ_[l] V']
  (ρ : Representation ℚ_[l] ↥(GK K) V) (ρ' : Representation ℚ_[l] ↥(GK K) V')
omit [FiniteDimensional ℚ_[l] V] [TopologicalSpace V]
  [IsModuleTopology ℚ_[l] V] [IsTopologicalAddGroup V] [ContinuousConstSMul ℚ_[l] V]
open GlobalTheory.BKRightExact
namespace UpperTheory.V.Loc.PosPhi
theorem _root_.solution {W : Type} [AddCommGroup W] [Module ℚ_[l] W] (σ : Representation ℚ_[l] ↥(GK K) W)
    (hc' : ∀ x, Continuous fun g => ρ' g x) (hn : NoFix (GK K).subtype ρ') (hW : NoFix (GK K).subtype σ)
    (f : V →ₗ[ℚ_[l]] V') (hf : ∀ g x, f (ρ g x) = ρ' g (f x)) (hi : Function.Injective f)
    (p : V' →ₗ[ℚ_[l]] W) (hp : ∀ g x, p (ρ' g x) = σ g (p x)) (hs : Function.Surjective p)
    (hex : Function.Exact f p) (c : ↥(GK K) → V) (x' : V' ⊗[ℚ_[l]] Bcr l)
    (hx' : ∀ g, f (c g) ⊗ₜ[ℚ_[l]] (1 : Bcr l) = actVB ((PP l).PD K) ρ' g x' - x') :
    ∃ x : V ⊗[ℚ_[l]] Bcr l, ∀ g, c g ⊗ₜ[ℚ_[l]] (1 : Bcr l) = actVB ((PP l).PD K) ρ g x - x := by
  obtain ⟨x', hφ, hx'⟩ := exists_fixed K ρ' hc' hn _ x' hx'
  have h0 : AlgebraTensorModule.map p (LinearMap.id : Bcr l →ₗ[ℚ_[l]] Bcr l) x' = 0 := by
    refine hW _ (fun g => ?_) ?_
    · rw [actC_eq, ← map_actVB ((PP l).PD K) p hp, ← sub_eq_zero, ← map_sub, ← hx',
        AlgebraTensorModule.map_tmul, hex.apply_apply_eq_zero, zero_tmul]
    · rw [phC_eq K, ← map_φVB, hφ]
  obtain ⟨x, hx⟩ := ((rTensor_exact (Bcr l) hex hs) x').1 h0
  replace hx : AlgebraTensorModule.map f (LinearMap.id : Bcr l →ₗ[ℚ_[l]] Bcr l) x = x' := hx
  have hinj : Function.Injective (AlgebraTensorModule.map f (LinearMap.id : Bcr l →ₗ[ℚ_[l]] Bcr l)) :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := Bcr l) f hi
  refine ⟨x, fun g => hinj ?_⟩
  rw [map_sub, map_actVB ((PP l).PD K) f hf, hx, ← hx', AlgebraTensorModule.map_tmul, LinearMap.id_apply]
end UpperTheory.V.Loc.PosPhi
