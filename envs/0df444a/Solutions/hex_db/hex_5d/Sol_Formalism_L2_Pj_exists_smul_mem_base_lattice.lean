-- Prove2me | solution 1 for Formalism.L2.Pj.exists_smul_mem_base_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:31:03.984241+00:00
-- url     : https://prove2.me/submissions/127351c9-40b6-4cc2-9fb4-a79e2aaa8501

import Mathlib
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField Formalism.BasicNotions FractionalIdeal
open scoped Pointwise
attribute [local instance] Formalism.L2.Pj.instStarUnitaryHost
namespace Formalism.L2.Pj
theorem _root_.solution (D : D7) (j : ℕ) (v : (D.sp.W j).V) :
    ∃ t ∈ nonZeroDivisors (𝓞 D.host.E), t • v ∈ (D.sp.W j).L0 := by
  have hv : v ∈ Submodule.span D.host.E ((D.sp.W j).L0 : Set (D.sp.W j).V) := by
    rw [(D.sp.W j).standardTuple_isLattice.span_eq_top]; trivial
  induction hv using Submodule.span_induction with
  | mem v hv => exact ⟨1, one_mem _, by rw [one_smul]; exact hv⟩
  | zero => exact ⟨1, one_mem _, by rw [smul_zero]; exact zero_mem _⟩
  | add v w _ _ hv hw =>
    obtain ⟨s, hs, hsv⟩ := hv
    obtain ⟨t, ht, htw⟩ := hw
    refine ⟨s * t, mul_mem hs ht, ?_⟩
    rw [smul_add, mul_comm s t, mul_smul, mul_comm t s, mul_smul]
    exact add_mem ((D.sp.W j).L0.smul_mem t hsv) ((D.sp.W j).L0.smul_mem s htw)
  | smul e v _ hv =>
    obtain ⟨s, hs, hsv⟩ := hv
    obtain ⟨⟨c, t⟩, hct⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 D.host.E)) e
    refine ⟨(t : 𝓞 D.host.E) * s, mul_mem t.2 hs, ?_⟩
    have : ((t : 𝓞 D.host.E) * s) • (e • v) = c • (s • v) := by
      rw [← algebraMap_smul D.host.E ((t : 𝓞 D.host.E) * s), ← algebraMap_smul D.host.E c, smul_smul,
        ← algebraMap_smul D.host.E s, smul_smul, map_mul, ← hct]
      congr 1; ring
    rw [this]
    exact (D.sp.W j).L0.smul_mem c hsv
end Formalism.L2.Pj
