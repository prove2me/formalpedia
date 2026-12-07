-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.modification_cadlag
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T03:07:26.613051+00:00
-- url     : https://prove2.me/submissions/42dc1306-1d59-4ff4-a47c-59eaac1c3972

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_31.hex_f5.Def_Kyprianou_Ch10_Draft_SkeletonExt
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Classical
open Kyprianou.Ch10 Kyprianou.Ch10.Draft

theorem solution {Ω : Type*} [MeasurableSpace Ω] (Y : Kyprianou.Ch10.CSBPRaw Ω) :
    ∀ (ω : Ω) (t : Kyprianou.Ch10.Time),
      Tendsto (fun s : Kyprianou.Ch10.Time => Kyprianou.Ch10.Draft.modProcess Y s ω) (nhdsWithin t (Set.Ici t))
        (𝓝 (Kyprianou.Ch10.Draft.modProcess Y t ω)) := by
  intro ω t
  by_cases h : cadlagSkeleton (skeleton Y ω)
  · have h' : cadlagSkeleton (skeleton Y ω) := h
    obtain ⟨g, hg, hga⟩ := h
    have hext : ∀ s : Time, ext s (skeleton Y ω) = g s := by
      intro s
      have hseq : Tendsto (fun n => ((ratSeq s n : ℚ≥0) : Time)) atTop (𝓝[Ici s] s) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (ratSeq_tendsto s)
        filter_upwards with n
        have hsp := (ratSeq_spec s n).1
        show s ≤ ((ratSeq s n : ℚ≥0) : Time)
        rw [← NNReal.coe_le_coe]
        exact_mod_cast le_of_lt hsp
      have hcomp : Tendsto (fun n => g ((ratSeq s n : ℚ≥0) : Time)) atTop (𝓝 (g s)) :=
        Tendsto.comp (hg s).1 hseq
      have hlim : Tendsto (fun n => (skeleton Y ω) (ratSeq s n)) atTop (𝓝 (g s)) :=
        hcomp.congr (fun n => hga (ratSeq s n))
      show liminf (fun n => (skeleton Y ω) (ratSeq s n)) atTop = g s
      exact hlim.liminf_eq
    have hfun : (fun s : Time => modProcess Y s ω) = g := by
      funext s
      show (if cadlagSkeleton (skeleton Y ω) then ext s (skeleton Y ω) else 0) = g s
      rw [if_pos h', hext s]
    have ht : modProcess Y t ω = g t := by
      show (if cadlagSkeleton (skeleton Y ω) then ext t (skeleton Y ω) else 0) = g t
      rw [if_pos h', hext t]
    rw [hfun, ht]
    exact (hg t).1
  · have hfun : (fun s : Time => modProcess Y s ω) = fun _ => (0 : Mass) := by
      funext s
      show (if cadlagSkeleton (skeleton Y ω) then ext s (skeleton Y ω) else 0) = 0
      rw [if_neg h]
    have ht : modProcess Y t ω = 0 := by
      show (if cadlagSkeleton (skeleton Y ω) then ext t (skeleton Y ω) else 0) = 0
      rw [if_neg h]
    rw [hfun, ht]
    exact tendsto_const_nhds
