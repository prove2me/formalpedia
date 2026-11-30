-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.exists_cell_functional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:27:10.495254+00:00
-- url     : https://prove2.me/submissions/2f9fafe3-7d72-484f-82ff-06feae8c57db

import Mathlib
import Definitions.hex_c0.hex_f0.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenFun
import Definitions.hex_31.hex_8b.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsCellFunctional
import Theorems.hex_06.hex_ff.Thm_DiscreteGroups_sglob_DzType_blk_eOne
import Theorems.hex_89.hex_69.Thm_DiscreteGroups_sglob_DzType_cellFun_wRev
import Theorems.hex_8c.hex_65.Thm_DiscreteGroups_sglob_DzType_cellVec_apply
import Theorems.hex_1f.hex_65.Thm_DiscreteGroups_sglob_DzType_continuous_ps
import Theorems.hex_16.hex_d1.Thm_DiscreteGroups_sglob_DzType_continuous_thC
import Theorems.hex_92.hex_70.Thm_DiscreteGroups_sglob_DzType_eOne_mk
import Theorems.hex_a0.hex_9e.Thm_DiscreteGroups_sglob_DzType_exists_compact_unip
import Theorems.hex_75.hex_fe.Thm_DiscreteGroups_sglob_DzType_exists_functional_of_finite
import Theorems.hex_e3.hex_35.Thm_DiscreteGroups_sglob_DzType_thC_mul
import Theorems.hex_9c.hex_c6.Thm_DiscreteGroups_sglob_DzType_thC_of_mem_KOne
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_d2.hex_9a.Thm_GlobalTheory_StepData_isOpen_KOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] DiscreteGroups.sglob.DzType.blk_eOne
attribute [local simp] DiscreteGroups.sglob.DzType.eOne_mk



set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.SplitWeil ValuativeRel Matrix MeasureTheory
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution {S : Subgroup (GL (Fin m) k)} (hS1 : KOne k (Fin m) ≤ S)
    (hS2 : S ≤ KO k (Fin m))
    (hS3 : ∀ y ∈ S, ∀ a b, a < b → valuation k (((y : GL (Fin m) k) : Matrix (Fin m) (Fin m) k) a b) < 1)
    (hS4 : ∀ y ∈ S, ∀ a, valuation k (((y : GL (Fin m) k) : Matrix (Fin m) (Fin m) k) a a) = 1)
    (ψ : AddChar k Circle) (hψc : Continuous ψ) (hψ : ∀ x, valuation k x < 1 → ψ x = 1) :
    ∃ l : Module.Dual ℂ (PS k m), IsFunctional ψ⁻¹ (psOne k m) l ∧ l (cellVec hS1 hS4) ≠ 0 := by
  suffices key : ∀ F : Finset (GL (Fin m) k), (↑F ⊆ (unipB k (Fin m) : Set (GL (Fin m) k))) →
      ∃ Λ : Module.Dual ℂ (PS k m), (∀ u ∈ F, ∀ x, Λ (psOne k m u x) = thC ψ u * Λ x) ∧ Λ (cellVec hS1 hS4) ≠ 0 by
    obtain ⟨l, hl, hlv⟩ := exists_functional_of_finite (psOne k m) (unipB k (Fin m) : Set (GL (Fin m) k)) (thC ψ)
      (cellVec hS1 hS4) key
    exact ⟨l, fun u hu x => hl u hu x, hlv⟩
  intro F hF
  obtain ⟨C, hCc, hCN, hFC⟩ := exists_compact_unip F (fun u hu => hF hu)
  letI : MeasurableSpace C := borel C
  haveI : BorelSpace C := ⟨rfl⟩
  haveI : CompactSpace C := isCompact_iff_compactSpace.mp hCc
  let μ : Measure C := Measure.haar
  let Φ : PS k m → C → ℂ := fun f c => f.1.1 (wRev k m * (c : GL (Fin m) k)⁻¹) * thC ψ (c : GL (Fin m) k)
  have hΦc : ∀ f, Continuous (Φ f) := fun f =>
    ((continuous_ps f).comp (continuous_const.mul continuous_subtype_val.inv)).mul
      ((continuous_thC ψ hψc).comp continuous_subtype_val)
  have hΦi : ∀ f, Integrable (Φ f) μ := fun f => (hΦc f).integrable_of_hasCompactSupport
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _))
  let Λ : Module.Dual ℂ (PS k m) :=
    { toFun := fun f => ∫ c, Φ f c ∂μ
      map_add' := fun f g => by
        rw [← integral_add (hΦi f) (hΦi g)]
        congr 1
        funext c
        simp [Φ, add_mul]
      map_smul' := fun a f => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        congr 1
        funext c
        simp [Φ, mul_assoc] }
  refine ⟨Λ, fun u hu x => ?_, ?_⟩
  · have huC : u ∈ C := hFC u hu
    have huN : u ∈ unipB k (Fin m) := hCN huC
    let uC : C := ⟨u, huC⟩
    show ∫ c, Φ (psOne k m u x) c ∂μ = thC ψ u * ∫ c, Φ x c ∂μ
    rw [← integral_mul_left_eq_self (Φ x) uC⁻¹, ← integral_const_mul]
    congr 1
    funext c
    have hcN : (c : GL (Fin m) k) ∈ unipB k (Fin m) := hCN c.2
    have e1 : ((uC⁻¹ * c : C) : GL (Fin m) k) = u⁻¹ * c := rfl
    have e2 : thC ψ (c : GL (Fin m) k) = thC ψ u * thC ψ (u⁻¹ * (c : GL (Fin m) k)) := by
      rw [← thC_mul ψ huN (mul_mem (inv_mem huN) hcN), mul_inv_cancel_left]
    simp only [Φ, e1]
    rw [e2, _root_.mul_inv_rev, inv_inv]
    show x.1.1 (wRev k m * (c : GL (Fin m) k)⁻¹ * u) * _ = _
    rw [mul_assoc (wRev k m)]
    ring
  · show ∫ c, Φ (cellVec hS1 hS4) c ∂μ ≠ 0
    set s : Set C := {c | (c : GL (Fin m) k) ∈ KOne k (Fin m)} with hsdef
    have hs : IsOpen s := GlobalTheory.StepData.isOpen_KOne.preimage continuous_subtype_val
    have hΦ : Φ (cellVec hS1 hS4) = s.indicator (fun _ => (1 : ℂ)) := by
      funext c
      simp only [Φ, cellVec_apply]
      rw [cellFun_wRev hS1 hS4 hS2 hS3 (hCN c.2)]
      by_cases hcK : (c : GL (Fin m) k) ∈ KOne k (Fin m)
      · rw [if_pos hcK, Set.indicator_of_mem (show c ∈ s from hcK), thC_of_mem_KOne ψ hψ hcK, one_mul]
      · rw [if_neg hcK, Set.indicator_of_notMem (show c ∉ s from hcK), zero_mul]
    rw [hΦ, integral_indicator_const _ hs.measurableSet]
    have hpos : 0 < μ.real s :=
      ENNReal.toReal_pos (hs.measure_ne_zero μ ⟨1, show ((1 : C) : GL (Fin m) k) ∈ KOne k (Fin m) from one_mem _⟩) (measure_ne_top μ s)
    rw [Complex.real_smul, mul_one]
    exact_mod_cast hpos.ne'
end DiscreteGroups.sglob.DzType
