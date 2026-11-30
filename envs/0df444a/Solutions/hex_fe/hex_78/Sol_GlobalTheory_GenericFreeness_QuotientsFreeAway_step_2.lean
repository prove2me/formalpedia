-- Prove2me | solution 2 for GlobalTheory.GenericFreeness.QuotientsFreeAway.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:53:27.740123+00:00
-- url     : https://prove2.me/submissions/57bc5db1-53df-4435-8bf3-303ef621a259

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
import Theorems.hex_6e.hex_e9.Thm_GlobalTheory_GenericFreeness_HasBasisAway_of_dvd
import Theorems.hex_7d.hex_08.Thm_GlobalTheory_GenericFreeness_IsBasisAway_union
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_9f.hex_3c.Thm_GlobalTheory_GenericFreeness_powerChain_mono
import Theorems.hex_43.hex_f6.Thm_GlobalTheory_GenericFreeness_map_powerChain_le
import Theorems.hex_0b.hex_b0.Thm_GlobalTheory_GenericFreeness_exists_hasBasisAway_powerChain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Submodule TensorProduct
open GlobalTheory
open GlobalTheory.GenericFreeness
universe u v
variable (R : Type*) [CommRing R] [IsDomain R] (A : Type*) [CommRing A] [Algebra R A]
variable {R A}
namespace GlobalTheory.GenericFreeness
namespace QuotientsFreeAway
theorem _root_.solution {B : Type*} {T : Type*} [CommRing B] [CommRing T] [Algebra A B]
    [Algebra A T] [Algebra B T] [IsScalarTower A B T] [IsNoetherianRing B] (t : T)
    (ht : Algebra.adjoin B {t} = ⊤) (H : QuotientsFreeAway.{_, v} R A B) :
    QuotientsFreeAway.{_, v} R A T := by
  intro M _ _ _ _ _ _ _ N hN
  letI : Algebra R B := ((algebraMap A B).comp (algebraMap R A)).toAlgebra
  haveI : IsScalarTower R A B := .of_algebraMap_eq' rfl
  letI : Module B M := Module.compHom M (algebraMap B T)
  haveI : IsScalarTower B T M := IsScalarTower.of_compHom B T M
  haveI : IsScalarTower A B M := .of_algebraMap_smul fun r x => by
    change algebraMap B T (algebraMap A B r) • x = _
    rw [← IsScalarTower.algebraMap_apply, algebraMap_smul]
  haveI : IsScalarTower R B M := .of_algebraMap_smul fun r x => by
    rw [IsScalarTower.algebraMap_apply R A B, algebraMap_smul, algebraMap_smul]
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := T) (M := M)
  obtain ⟨s', rfl⟩ := hN
  let M₀ : Submodule B M := span B (s ∪ s' : Set M)
  haveI : Module.Finite B M₀ :=
    Module.Finite.span_of_finite B (s.finite_toSet.union s'.finite_toSet)
  let τ : Module.End B M := (LinearMap.lsmul T M t).restrictScalars B
  obtain ⟨a, ha0, ha⟩ := exists_hasBasisAway_powerChain (R := R) τ M₀ fun K => by
    simpa using H (M₀ ⧸ K) ⊥ fg_bot
  have htop : (⨆ d, (powerChain τ M₀ d).restrictScalars R) = ⊤ := by
    have hdir := (powerChain_mono τ M₀).directed_le
    have key : ∀ (c : T), ∀ x ∈ ⨆ d, powerChain τ M₀ d, c • x ∈ ⨆ d, powerChain τ M₀ d := by
      intro c
      have hc : c ∈ Algebra.adjoin B {t} := ht ▸ Algebra.mem_top
      induction hc using Algebra.adjoin_induction with
      | mem y hy =>
        intro x hx
        obtain rfl : y = t := hy
        obtain ⟨d, hd⟩ := (mem_iSup_of_directed _ hdir).1 hx
        exact mem_iSup_of_mem (d + 1) (map_powerChain_le τ M₀ d (mem_map_of_mem hd))
      | algebraMap r => exact fun x hx => smul_mem _ r hx
      | add y z _ _ hy hz => exact fun x hx => add_smul y z x ▸ add_mem (hy x hx) (hz x hx)
      | mul y z _ _ hy hz => exact fun x hx => mul_smul y z x ▸ hy _ (hz x hx)
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ span T (s : Set M) := hs ▸ mem_top
    have : x ∈ ⨆ d, powerChain τ M₀ d := by
      induction hx using span_induction with
      | mem y hy => exact mem_iSup_of_mem 0 (subset_span (Or.inl hy))
      | zero => exact zero_mem _
      | add y z _ _ hy hz => exact add_mem (hy trivial) (hz trivial)
      | smul c y _ hy => exact key c y (hy trivial)
    obtain ⟨d, hd⟩ := (mem_iSup_of_directed _ hdir).1 this
    exact mem_iSup_of_mem d hd
  rw [htop] at ha
  have hle : span A (s' : Set M) ≤ M₀.restrictScalars A :=
    span_le.2 fun x hx => subset_span (Or.inr hx)
  obtain ⟨b, hb0, hb⟩ := H M₀ ((span A (s' : Set M)).comap (M₀.subtype.restrictScalars A)) (by
    apply fg_of_fg_map_injective (M₀.subtype.restrictScalars A) Subtype.val_injective
    rw [map_comap_eq_of_le]
    · exact ⟨s', rfl⟩
    · intro x hx
      exact ⟨⟨x, hle hx⟩, rfl⟩)
  have hb' := HasBasisAway.map (M₀.subtype.restrictScalars R)
    ((span A (s' : Set M)).restrictScalars R) hb
  have he : (span A (s' : Set M)).restrictScalars R ⊔
      LinearMap.range (M₀.subtype.restrictScalars R) = M₀.restrictScalars R := by
    apply le_antisymm
    · exact sup_le (fun x hx => hle hx) (by rintro _ ⟨x, rfl⟩; exact x.2)
    · exact fun x hx => mem_sup_right ⟨⟨x, hx⟩, rfl⟩
  rw [he] at hb'
  exact ⟨a * b, mul_ne_zero ha0 hb0, (hb'.of_dvd (dvd_mul_left b a)).trans (fun x hx => hle hx)
    le_top (ha.of_dvd (dvd_mul_right a b))⟩
end QuotientsFreeAway
end GlobalTheory.GenericFreeness
