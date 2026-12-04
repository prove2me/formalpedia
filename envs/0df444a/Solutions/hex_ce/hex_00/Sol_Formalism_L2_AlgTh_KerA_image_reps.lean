-- Prove2me | solution 1 for Formalism.L2.AlgTh.KerA.image_reps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:48:44.87663+00:00
-- url     : https://prove2.me/submissions/bc07f6e2-b800-4c7d-b90c-3f6b8c48010c

import Definitions.hex_2b.hex_4f.Def_Formalism_LocalToGlobal_AlgebraicTheory_DefsKer
import Definitions.hex_0d.hex_bd.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_ScalarConst
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_02.hex_da.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_LinearSubstitutionDiagonal
import Theorems.hex_16.hex_23.Thm_Formalism_L2_AlgTh_KerA_mem_killIn
import Theorems.hex_e0.hex_f4.Thm_Formalism_L2_AlgTh_KerA_natCast_smul
import Theorems.hex_22.hex_5c.Thm_Formalism_L2_AlgTh_KerA_mem_of_coprime
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_92.hex_d3.Thm_Formalism_L2_Th1_H_repsExist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (matH IsLat IsReps opU sumU taylorMv relIdx imgLat repsExist)
open Formalism.L2.Th1.G (linSub)
open Formalism.L2.AlgTh.KerA
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
namespace Formalism.L2.AlgTh.KerA
theorem _root_.solution [DecidableEq V] (B Λ : AddSubgroup V) (m₁ m₂ : ℕ) (hcop : Nat.Coprime m₁ m₂)
    (hkill : ∀ y ∈ B, (((m₁ * m₂ : ℕ) : ℂ)) • y ∈ Λ) (S₁ S₂ : Finset V)
    (h1 : IsReps Λ (killIn (m₁ : ℂ) B Λ) S₁) (h2 : IsReps Λ (killIn (m₂ : ℂ) B Λ) S₂) :
    IsReps Λ B ((S₁ ×ˢ S₂).image fun q => q.1 + q.2) ∧ Set.InjOn (fun q : V × V => q.1 + q.2) ↑(S₁ ×ˢ S₂) := by
  have cz : ∀ (k : ℕ) (y : V), ((k : ℂ)) • y = ((k : ℤ)) • y := fun k y => by
    rw [natCast_smul, natCast_zsmul]
  have km : ∀ (k : ℕ) {y : V}, y ∈ killIn (k : ℂ) B Λ ↔ y ∈ B ∧ ((k : ℤ)) • y ∈ Λ := by
    intro k y
    rw [mem_killIn, cz]
  obtain ⟨hS1B, hS1d, hS1c⟩ := h1
  obtain ⟨hS2B, hS2d, hS2c⟩ := h2
  have sep : ∀ a ∈ S₁, ∀ b ∈ S₂, ∀ a' ∈ S₁, ∀ b' ∈ S₂, (a + b) - (a' + b') ∈ Λ → a = a' ∧ b = b' := by
    intro a ha b hb a' ha' b' hb' h
    have hA := (km m₁).1 (hS1B a ha)
    have hA' := (km m₁).1 (hS1B a' ha')
    have hB := (km m₂).1 (hS2B b hb)
    have hB' := (km m₂).1 (hS2B b' hb')
    have hsum : (a - a') + (b - b') ∈ Λ := by
      have e : (a + b) - (a' + b') = (a - a') + (b - b') := by abel
      rwa [e] at h
    have h1d : ((m₁ : ℤ)) • (a - a') ∈ Λ := by
      rw [zsmul_sub]
      exact Λ.sub_mem hA.2 hA'.2
    have h2d : ((m₂ : ℤ)) • (b - b') ∈ Λ := by
      rw [zsmul_sub]
      exact Λ.sub_mem hB.2 hB'.2
    have h1e : ((m₁ : ℤ)) • (b - b') ∈ Λ := by
      have e : ((m₁ : ℤ)) • (b - b') = ((m₁ : ℤ)) • ((a - a') + (b - b')) - ((m₁ : ℤ)) • (a - a') := by
        rw [smul_add]
        abel
      rw [e]
      exact Λ.sub_mem (Λ.zsmul_mem hsum _) h1d
    have hbΛ : b - b' ∈ Λ := mem_of_coprime hcop (by rw [cz]; exact h1e) (by rw [cz]; exact h2d)
    have haΛ : a - a' ∈ Λ := by
      have e : a - a' = ((a - a') + (b - b')) - (b - b') := by abel
      rw [e]
      exact Λ.sub_mem hsum hbΛ
    exact ⟨hS1d a ha a' ha' haΛ, hS2d b hb b' hb' hbΛ⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.1 hq
    exact B.add_mem ((km m₁).1 (hS1B _ hq1)).1 ((km m₂).1 (hS2B _ hq2)).1
  · intro x hx y hy hxy
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.1 hq
    obtain ⟨hr1, hr2⟩ := Finset.mem_product.1 hr
    obtain ⟨e1, e2⟩ := sep _ hq1 _ hq2 _ hr1 _ hr2 hxy
    show q.1 + q.2 = r.1 + r.2
    rw [e1, e2]
  · intro y hy
    have hg : (Nat.gcdA m₁ m₂) * (m₁ : ℤ) + (Nat.gcdB m₁ m₂) * (m₂ : ℤ) = 1 := by
      have h := Nat.gcd_eq_gcd_ab m₁ m₂
      rw [hcop.gcd_eq_one] at h
      push_cast at h
      linarith
    have hky : ((m₁ : ℤ) * (m₂ : ℤ)) • y ∈ Λ := by
      have h := hkill y hy
      rw [cz] at h
      push_cast at h
      exact h
    have hu : ((Nat.gcdB m₁ m₂) * (m₂ : ℤ)) • y ∈ killIn (m₁ : ℂ) B Λ := by
      rw [km]
      refine ⟨B.zsmul_mem hy _, ?_⟩
      rw [smul_smul, show (m₁ : ℤ) * ((Nat.gcdB m₁ m₂) * (m₂ : ℤ)) = (Nat.gcdB m₁ m₂) * ((m₁ : ℤ) * (m₂ : ℤ)) by ring,
        ← smul_smul]
      exact Λ.zsmul_mem hky _
    have hv : ((Nat.gcdA m₁ m₂) * (m₁ : ℤ)) • y ∈ killIn (m₂ : ℂ) B Λ := by
      rw [km]
      refine ⟨B.zsmul_mem hy _, ?_⟩
      rw [smul_smul, show (m₂ : ℤ) * ((Nat.gcdA m₁ m₂) * (m₁ : ℤ)) = (Nat.gcdA m₁ m₂) * ((m₁ : ℤ) * (m₂ : ℤ)) by ring,
        ← smul_smul]
      exact Λ.zsmul_mem hky _
    obtain ⟨y₁, hy₁, d₁⟩ := hS1c _ hu
    obtain ⟨y₂, hy₂, d₂⟩ := hS2c _ hv
    refine ⟨y₁ + y₂, Finset.mem_image.2 ⟨(y₁, y₂), Finset.mem_product.2 ⟨hy₁, hy₂⟩, rfl⟩, ?_⟩
    have hsplit : ((Nat.gcdB m₁ m₂) * (m₂ : ℤ)) • y + ((Nat.gcdA m₁ m₂) * (m₁ : ℤ)) • y = y := by
      rw [← add_smul, show (Nat.gcdB m₁ m₂) * (m₂ : ℤ) + (Nat.gcdA m₁ m₂) * (m₁ : ℤ) = 1 by linarith, one_smul]
    have e : y - (y₁ + y₂) = (((Nat.gcdB m₁ m₂) * (m₂ : ℤ)) • y - y₁) + (((Nat.gcdA m₁ m₂) * (m₁ : ℤ)) • y - y₂) := by
      rw [sub_add_sub_comm, hsplit]
    rw [e]
    exact Λ.add_mem d₁ d₂
  · intro q hq r hr hqr
    rw [Finset.coe_product, Set.mem_prod] at hq hr
    have hqr' : q.1 + q.2 = r.1 + r.2 := hqr
    have h0 : (q.1 + q.2) - (r.1 + r.2) ∈ Λ := by
      rw [hqr', sub_self]
      exact Λ.zero_mem
    obtain ⟨e1, e2⟩ := sep _ hq.1 _ hq.2 _ hr.1 _ hr.2 h0
    exact Prod.ext e1 e2
end Formalism.L2.AlgTh.KerA
