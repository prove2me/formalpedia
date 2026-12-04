-- Prove2me | solution 1 for GlobalTheory.ColPeriodCompare.exists_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:15:43.691309+00:00
-- url     : https://prove2.me/submissions/93393367-6461-4f41-b04a-b22308942fde

import Mathlib
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_7e.hex_71.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_BadPrimesPeriodBound
import Definitions.hex_10.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ColumnAvoidanceConditions
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
import Definitions.hex_dd.hex_31.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChainCompatibleTwistTransport
import Definitions.hex_64.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChainWideTwistTransport
import Theorems.hex_9c.hex_fc.Thm_GlobalTheory_ColPeriodCompare_exists_proj
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColPeriodCompare
open NumberField IsDedekindDomain
variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V]
namespace GlobalTheory.ColPeriodCompare
theorem _root_.solution {N : Type} [AddCommGroup N] [Module K N] (L : Submodule (𝓞 K) V) (hfg : L.FG)
    (hsp : Submodule.span K (L : Set V) = ⊤) (i γ : N →ₗ[K] V) (hi : Function.Injective i) (hγ : Function.Injective γ)
    (hr : LinearMap.range γ = LinearMap.range i) (hL : ∀ x, i x ∈ L ↔ γ x ∈ L) :
    ∃ β : V ≃ₗ[K] V, (∀ x, β (i x) = γ x) ∧ (∀ v, v ∈ L ↔ β v ∈ L) ∧
      ∀ v, v ∈ LinearMap.range i ↔ β v ∈ LinearMap.range i := by
  obtain ⟨P, hPW, hPid, hPL⟩ := exists_proj L hfg hsp (LinearMap.range i)
  let ei := LinearEquiv.ofInjective i hi
  let p : V →ₗ[K] N := ei.symm.toLinearMap ∘ₗ P.codRestrict _ hPW
  have hip : ∀ v, i (p v) = P v := fun v => congrArg Subtype.val (ei.apply_symm_apply ⟨P v, hPW v⟩)
  have hpi : ∀ x, p (i x) = x := fun x => hi (by rw [hip, hPid _ ⟨x, rfl⟩])
  have hγi : ∀ x, i (p (γ x)) = γ x := fun x => by rw [hip, hPid _ (hr ▸ ⟨x, rfl⟩)]
  have hbij : Function.Bijective (p ∘ₗ γ) := by
    refine ⟨fun x y h => hγ ?_, fun x => ?_⟩
    · rw [← hγi, ← hγi y]; exact congrArg i h
    · obtain ⟨y, hy⟩ : i x ∈ LinearMap.range γ := hr ▸ ⟨x, rfl⟩
      exact ⟨y, by rw [LinearMap.comp_apply, hy, hpi]⟩
  let a := LinearEquiv.ofBijective _ hbij
  have ha : ∀ x, i (a x) = γ x := hγi
  have ha' : ∀ x, γ (a.symm x) = i x := fun x => by rw [← ha, a.apply_symm_apply]
  have hpγ : ∀ x, p (γ x) = a x := fun x => rfl
  let f : V →ₗ[K] V := LinearMap.id + γ ∘ₗ p - i ∘ₗ p
  let g : V →ₗ[K] V := LinearMap.id + i ∘ₗ a.symm.toLinearMap ∘ₗ p - i ∘ₗ p
  have hf : ∀ v, f v = v + γ (p v) - i (p v) := fun v => rfl
  have hg : ∀ v, g v = v + i (a.symm (p v)) - i (p v) := fun v => rfl
  have hgf : ∀ v, g (f v) = v := fun v => by
    have : p (f v) = a (p v) := by rw [hf, map_sub, map_add, hpi, hpγ]; abel
    rw [hg, this, a.symm_apply_apply, ha, hf]; abel
  have hfg' : ∀ v, f (g v) = v := fun v => by
    have : p (g v) = a.symm (p v) := by rw [hg, map_sub, map_add, hpi, hpi]; abel
    rw [hf, this, ha', hg]; abel
  refine ⟨LinearEquiv.ofLinear f g (LinearMap.ext hfg') (LinearMap.ext hgf), fun x => ?_, fun v => ⟨fun h => ?_, fun h => ?_⟩,
    fun v => ⟨fun h => ?_, fun h => ?_⟩⟩
  · change f (i x) = γ x
    rw [hf, hpi]; abel
  · change f v ∈ L
    have h1 : i (p v) ∈ L := hip v ▸ hPL v h
    exact L.sub_mem (L.add_mem h ((hL _).1 h1)) h1
  · change f v ∈ L at h
    rw [← hgf v, hg]
    have h1 : i (p (f v)) ∈ L := hip (f v) ▸ hPL _ h
    exact L.sub_mem (L.add_mem h ((hL _).2 (ha' _ ▸ h1))) h1
  · change f v ∈ _
    exact Submodule.sub_mem _ (Submodule.add_mem _ h (hr ▸ ⟨_, rfl⟩)) ⟨_, rfl⟩
  · change f v ∈ _ at h
    rw [← hgf v, hg]
    exact Submodule.sub_mem _ (Submodule.add_mem _ h ⟨_, rfl⟩) ⟨_, rfl⟩
end GlobalTheory.ColPeriodCompare
