-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.exists_minor_of_li
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:48:16.022875+00:00
-- url     : https://prove2.me/submissions/97526763-634f-49c0-b511-d203b320b6c0

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_4c.hex_09.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IteratedWeightAtVanishingOrder
import Definitions.hex_c9.hex_d8.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WedgeDetNz
import Definitions.hex_57.hex_0e.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsGlobalFamilyZeroChoice
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution {F : Type} [Field F] {ρ d : ℕ} (u : Fin ρ → Fin d → F) (hu : LinearIndependent F u) :
    ∃ J : Fin ρ → Fin d, (Matrix.of fun i k => u k (J i)).det ≠ 0 := by
  classical

  have hspan : Submodule.span F (Set.range fun l : Fin d => fun k : Fin ρ => u k l) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 := Matrix.rank_eq_finrank_span_cols (u : Matrix (Fin ρ) (Fin d) F)
    have h2 := Matrix.rank_eq_finrank_span_row (u : Matrix (Fin ρ) (Fin d) F)
    have h3 : Module.finrank F (Submodule.span F (Set.range u)) = ρ := by
      rw [finrank_span_eq_card hu, Fintype.card_fin]
    rw [Module.finrank_fin_fun]
    exact h1.symm.trans (h2.trans h3)
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' (K := F) (fun l : Fin d => fun k : Fin ρ => u k l)
  haveI : Finite κ := Finite.of_injective a ha
  haveI := Fintype.ofFinite κ
  have hcard : Fintype.card κ = ρ := by
    have h := finrank_span_eq_card hli
    rw [hsp, hspan, finrank_top, Module.finrank_fin_fun] at h
    exact h.symm
  let e : Fin ρ ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, ?_⟩
  have hrows : LinearIndependent F (fun i => (Matrix.of fun i k => u k ((a ∘ e) i)) i) :=
    hli.comp e e.injective
  have hU := Matrix.linearIndependent_rows_iff_isUnit.mp hrows
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hU).ne_zero
end Formalism.MainNotions.Gaps.EtaleWeightGaps
