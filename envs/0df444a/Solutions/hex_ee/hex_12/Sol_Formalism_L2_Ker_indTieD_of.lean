-- Prove2me | solution 1 for Formalism.L2.Ker.indTieD_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:39:22.192085+00:00
-- url     : https://prove2.me/submissions/0f78eb86-7462-4461-a0fd-2dd2efaf2313

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Theorems.hex_1b.hex_a2.Thm_Formalism_L2_Ker_lf_halfB_iff
import Theorems.hex_0f.hex_63.Thm_Formalism_L2_Ker_ti_mul_mono
import Theorems.hex_67.hex_9d.Thm_Formalism_L2_Ker_ti_exists_lift
import Theorems.hex_62.hex_ea.Thm_Formalism_L2_Ker_ti_onV
import Theorems.hex_84.hex_05.Thm_Formalism_L2_Ker_ti_mem_laV
import Theorems.hex_04.hex_b9.Thm_Formalism_L2_Ker_exists_reps_AB
import Theorems.hex_8d.hex_03.Thm_Formalism_L2_Ker_repsOf_spec
import Theorems.hex_a0.hex_d7.Thm_Formalism_L2_Ker_twist_expand_lattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
namespace Formalism.L2.Ker
theorem _root_.solution {X : Fields} (A : Amb X) (a b : ℕ) (Sall : Finset (HeightOneSpectrum (𝓞 X.E))) (D : ℕ) (hD : 0 < D)
    (h : A.HeisHyp a b Sall) (hL : A.LiftIndep a b Sall) (hR : A.Refine a b Sall D) : A.IndTieD a b Sall D := by
  intro N N' c x hRg _ z
  obtain ⟨hN, hN', hc, hcD, hx⟩ := hRg
  obtain ⟨hδ, hne, hconj, hAA, hall⟩ := h
  obtain ⟨hθ, hlev⟩ := hall N N' hN hN'
  obtain ⟨hyp, r1, r2, r3⟩ := hlev D hD
  have := hne
  obtain ⟨s, hsA, hsx⟩ := ti_exists_lift A.AA Sall N N' hN.1.fg hN'.1.span_eq_top hAA hD hx
  have hsx' : s - x ∈ mulLat c (homAt Sall N N') := ti_mul_mono hcD _ hsx
  rw [hL N N' c x s hN hN' hc ⟨⟨D, hD, hsA⟩, hsx'⟩ z]
  congr 1
  have hSX := repsOf_spec _ _ r3
  have hSA := repsOf_spec _ _ r1
  have hSB := repsOf_spec _ _ r2
  obtain ⟨T, hT⟩ := exists_reps_AB _ _ _ _ _ hSX hSA
  rw [hR N N' c s hN hN' hc hcD hD hsA T hT z]
  have hInv : InvOn (AC (X.embC A.σ₀) A.δ A.AA Sall N N' D) (BC (X.embC A.σ₀) A.δ A.AA Sall N N' D)
      (onV (X.embC A.σ₀) A.δ (cosInd Sall N N' c x)) := by
    intro t ht m hm hmB
    obtain ⟨t0, ht0, rfl⟩ := ht
    obtain ⟨m0, hm0, rfl⟩ := hm
    rw [← map_add, ti_onV _ hδ, ti_onV _ hδ]
    have hm0B : m0 ∈ halfBO Sall (perO A.AA N N') D := (ti_mem_laV _ hδ _ _).1 hmB
    have hm0c : m0 ∈ mulLat c (homAt Sall N N') := ti_mul_mono hcD _ ((lf_halfB_iff A Sall hAA N N' hN.1.fg hD hD hm0).1 hm0B)
    unfold cosInd
    by_cases hq : t0 - x ∈ mulLat c (homAt Sall N N')
    · have hq' : t0 + m0 - x ∈ mulLat c (homAt Sall N N') := by
        have e : t0 + m0 - x = (t0 - x) + m0 := by abel
        rw [e]; exact add_mem hq hm0c
      rw [if_pos hq, if_pos hq']
    · have hq' : ¬ t0 + m0 - x ∈ mulLat c (homAt Sall N N') := by
        intro h1
        apply hq
        have e : t0 - x = (t0 + m0 - x) - m0 := by abel
        rw [e]; exact sub_mem h1 hm0c
      rw [if_neg hq, if_neg hq']
  have hE := twist_expand_lattice _ _ _ _ _ _ hyp T _ _ _ hT hSX hSA hSB (volC A.AA Sall N N') (A.e a b N N') hθ _ hInv z
  unfold xiC xiV
  rw [hE]
  refine Finset.sum_congr rfl fun t ht => ?_
  congr 1
  obtain ⟨t0, ht0, rfl⟩ := hT.1 t ht
  rw [ti_onV _ hδ, ← map_sub]
  have hiff : embH (X.embC A.σ₀) A.δ (t0 - s) ∈ BC (X.embC A.σ₀) A.δ A.AA Sall N N' c ↔ t0 - x ∈ mulLat c (homAt Sall N N') := by
    constructor
    · intro h1
      have h2 := (lf_halfB_iff A Sall hAA N N' hN.1.fg hc hD (sub_mem ht0 hsA)).1 ((ti_mem_laV _ hδ _ _).1 h1)
      have e : t0 - x = (t0 - s) + (s - x) := by abel
      rw [e]; exact add_mem h2 hsx'
    · intro h1
      have h2 : t0 - s ∈ mulLat c (homAt Sall N N') := by
        have e : t0 - s = (t0 - x) - (s - x) := by abel
        rw [e]; exact sub_mem h1 hsx'
      exact (ti_mem_laV _ hδ _ _).2 ((lf_halfB_iff A Sall hAA N N' hN.1.fg hc hD (sub_mem ht0 hsA)).2 h2)
  unfold indL cosInd
  by_cases hq : t0 - x ∈ mulLat c (homAt Sall N N')
  · rw [if_pos (hiff.2 hq), if_pos hq]
  · rw [if_neg (fun h1 => hq (hiff.1 h1)), if_neg hq]
end Formalism.L2.Ker
