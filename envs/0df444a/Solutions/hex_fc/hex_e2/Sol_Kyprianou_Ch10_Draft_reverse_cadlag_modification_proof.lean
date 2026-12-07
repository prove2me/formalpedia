-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.reverse_cadlag_modification_proof
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T08:21:19.270196+00:00
-- url     : https://prove2.me/submissions/ab5f8517-520a-401a-9f87-7641a5f3e491

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_d4.hex_4d.Def_Kyprianou_Ch10_Draft_SkeletonExtS
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Theorems.hex_fb.hex_85.Thm_Kyprianou_Ch10_Draft_cadlagSkeleton_borel
import Theorems.hex_69.hex_36.Thm_Kyprianou_Ch10_Draft_modificationS_process_measurable
import Theorems.hex_b8.hex_c0.Thm_Kyprianou_Ch10_Draft_modificationS_starts_at
import Theorems.hex_be.hex_76.Thm_Kyprianou_Ch10_Draft_modificationS_cadlag
import Theorems.hex_5e.hex_91.Thm_Kyprianou_Ch10_Draft_disagreement_subset_null
import Theorems.hex_5c.hex_4a.Thm_Kyprianou_Ch10_Draft_branching_transfer
import Theorems.hex_d0.hex_93.Thm_Kyprianou_Ch10_Draft_mechanism_transfer
import Theorems.hex_de.hex_39.Thm_Kyprianou_Ch10_Draft_lampertiReverse_ae
import Theorems.hex_fd.hex_a1.Thm_Kyprianou_Ch10_Draft_pathMarkov_transfer
import Theorems.hex_7f.hex_ab.Thm_Kyprianou_Ch10_Draft_exists_null_cadlag_compl
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Classical
open Kyprianou.Ch10 Kyprianou.Ch10.Draft

/-- G1 (Block G assembly, S-side only — R2' fallback, block-g/DESIGN.md §G1):
the rational-skeleton modification Y' of an a.s.-cadlag CSBP Y, built from
modProcessS. hAgree reuses D4's inline hext argument. hE_dis is seeded from
E1 + hAgree (the disagreement set sits inside the non-cadlag null set), which
breaks the E2/modCSBP circularity: D3' needs hE_dis to build Y', and E2
needs a complete Y'. Once Y' is built, hE_raw is E2 in raw form, and the
transfers F1/F2/F3/F4 close the remaining conjuncts. No SkeletonExt anywhere. -/
theorem solution :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : Kyprianou.Ch10.CSBPRaw Ω) (T : Kyprianou.Ch10.Mechanism.Parameters),
        Kyprianou.Ch10.HasBranching Y →
        Kyprianou.Ch10.HasPathMarkov Y →
        Kyprianou.Ch10.StageDPathwise.HasAlmostSureCadlag Y →
        Kyprianou.Ch10.HasIdentifiedMechanism Y T →
        ∃ Y' : Kyprianou.Ch10.CSBPRaw Ω,
          (∀ x : Kyprianou.Ch10.Time, Y'.law x = Y.law x) ∧
          (∀ (ω : Ω) (t : Kyprianou.Ch10.Time),
            Tendsto (fun s : Kyprianou.Ch10.Time => Y'.process s ω)
              (nhdsWithin t (Set.Ici t)) (nhds (Y'.process t ω))) ∧
          Kyprianou.Ch10.HasBranching Y' ∧
          Kyprianou.Ch10.HasPathMarkov Y' ∧
          Kyprianou.Ch10.HasIdentifiedMechanism Y' T ∧
          (∀ x : Kyprianou.Ch10.Time, ∀ᵐ ω ∂ Y.law x, ∀ t : Kyprianou.Ch10.Time,
            Kyprianou.Ch10.lampertiReverse Y' ω t =
              Kyprianou.Ch10.lampertiReverse Y ω t) := by
  intro Ω m Y T hBr hPM hCad hMech
  letI : MeasurableSpace Ω := m
  have hS : MeasurableSet {a | Kyprianou.Ch10.Draft.cadlagSkeleton a} :=
    Kyprianou.Ch10.Draft.cadlagSkeleton_borel.2
  -- hAgree: on a cadlag path the modification equals the path pointwise
  -- (D4's inline hext argument, with g := Y.process · ω).
  have hAgree : ∀ ω : Ω,
      ProbabilityTheory.IsCadlag (fun t => Y.process t ω) →
      ∀ t : Kyprianou.Ch10.Time, modProcessS Y t ω = Y.process t ω := by
    intro ω hCadlag t
    have hSω : cadlagSkeleton (skeletonS Y ω) :=
      ⟨fun t => Y.process t ω, hCadlag, fun q => rfl⟩
    have hext : ∀ s : Time, extS s (skeletonS Y ω) = Y.process s ω := by
      intro s
      have hseq : Tendsto (fun n => ((ratSeqS s n : ℚ≥0) : Time)) atTop (𝓝[Ici s] s) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (ratSeqS_tendsto s)
        filter_upwards with n
        have hsp := (ratSeqS_spec s n).1
        show s ≤ ((ratSeqS s n : ℚ≥0) : Time)
        rw [← NNReal.coe_le_coe]
        exact_mod_cast le_of_lt hsp
      have hcomp : Tendsto (fun n => Y.process ((ratSeqS s n : ℚ≥0) : Time) ω) atTop
          (𝓝 (Y.process s ω)) :=
        Tendsto.comp (hCadlag s).1 hseq
      have hlim : Tendsto (fun n => (skeletonS Y ω) (ratSeqS s n)) atTop
          (𝓝 (Y.process s ω)) :=
        hcomp.congr (fun n => rfl)
      show liminf (fun n => (skeletonS Y ω) (ratSeqS s n)) atTop = Y.process s ω
      exact hlim.liminf_eq
    show (if cadlagSkeleton (skeletonS Y ω) then extS t (skeletonS Y ω) else 0)
      = Y.process t ω
    rw [if_pos hSω, hext t]
  -- hE_dis, seeded from E1 + hAgree (see header comment): the disagreement
  -- set sits inside the non-cadlag null set, so E1's null set covers it.
  have hE_dis : ∀ x : Time, ∃ N : Set Ω, MeasurableSet N ∧ Y.law x N = 0 ∧
      disagreeSetS Y ⊆ N := by
    intro x
    obtain ⟨N, hNmeas, hN0, hNsub⟩ :=
      Kyprianou.Ch10.Draft.exists_null_cadlag_compl Y hCad x
    refine ⟨N, hNmeas, hN0, ?_⟩
    intro ω hω
    apply hNsub
    show ¬ ProbabilityTheory.IsCadlag (fun t => Y.process t ω)
    intro hCadlag
    have hω' : ∃ t : Time, modProcessS Y t ω ≠ Y.process t ω := hω
    obtain ⟨t, ht⟩ := hω'
    exact ht (hAgree ω hCadlag t)
  -- The modification Y' (aux def, proof-internal).
  let Y' : CSBPRaw Ω := ⟨fun t ω => modProcessS Y t ω, Y.law, Y.probability,
    fun t => Kyprianou.Ch10.Draft.modificationS_process_measurable Y t,
    fun x => Kyprianou.Ch10.Draft.modificationS_starts_at Y hE_dis x⟩
  have hlaw : ∀ x : Time, Y'.law x = Y.law x := fun x => rfl
  -- hE_raw via E2 (raw form, for the transfers).
  have hE_raw : ∀ x : Time, ∃ N : Set Ω, MeasurableSet N ∧ Y.law x N = 0 ∧
      {ω | ∃ t : Time, Y'.process t ω ≠ Y.process t ω} ⊆ N :=
    fun x => Kyprianou.Ch10.Draft.disagreement_subset_null Y Y' hCad hAgree x
  -- hKern: extendedTransition agrees (⊤ case: both dirac ⊤; finite case:
  -- transition equality by Measure.map_congr + hlaw + fixed-time ae_eq).
  have hKern : ∀ (t : Time) (m : Mass),
      Kyprianou.Ch10.extendedTransition Y' t m =
        Kyprianou.Ch10.extendedTransition Y t m := by
    intro t m
    by_cases hm : m = ⊤
    · rw [hm]
      exact (Kyprianou.Ch10.extendedTransition_top Y' t).trans
        (Kyprianou.Ch10.extendedTransition_top Y t).symm
    · show (if m = ⊤ then Measure.dirac (⊤ : Mass) else transition Y' t m.toNNReal) =
        (if m = ⊤ then Measure.dirac (⊤ : Mass) else transition Y t m.toNNReal)
      rw [if_neg hm, if_neg hm]
      show (Y'.law m.toNNReal).map (Y'.process t) =
        (Y.law m.toNNReal).map (Y.process t)
      rw [hlaw]
      apply Measure.map_congr
      obtain ⟨N, _hNmeas, hN0, hNsub⟩ := hE_raw m.toNNReal
      refine MeasureTheory.mem_ae_iff.mpr ?_
      rw [Set.compl_setOf]
      apply MeasureTheory.measure_mono_null _ hN0
      intro ω hω
      exact hNsub ⟨t, hω⟩
  refine ⟨Y', hlaw, Kyprianou.Ch10.Draft.modificationS_cadlag Y,
    Kyprianou.Ch10.Draft.branching_transfer Y Y' hBr hlaw hE_raw,
    Kyprianou.Ch10.Draft.pathMarkov_transfer Y Y' hS Y'.measurable_coordinate
      hlaw hE_raw hKern hPM,
    Kyprianou.Ch10.Draft.mechanism_transfer Y Y' T hMech hlaw hE_raw,
    fun x => Kyprianou.Ch10.Draft.lampertiReverse_ae Y Y' hE_raw x⟩
