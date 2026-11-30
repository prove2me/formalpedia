-- Prove2me | Theorems.hex_21.hex_b7.Thm_P2M_Formalism_MainNotions_BridgeLemma__sum_eq_sum_over_class_reps_17ffcd085110
-- name    : P2M_Formalism_MainNotions_BridgeLemma__sum_eq_sum_over_class_reps_17ffcd085110
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:01:08.118141+00:00
-- url     : https://prove2.me/theorems/21b7ccfe-0e3e-50fc-b224-da7a27b858f6
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  sum eq sum over class reps 17ffcd085110: P2 M Formalism Main Notions Bridge Lemma  sum eq sum over class reps 17ffcd085110
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  sum eq sum over class reps 17ffcd085110 construction uses the P2 M Formalism Main Notions Bridge Lemma  sum eq sum over class reps 17ffcd085110 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GluingMassOfFibreStructure.lean#L74-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GluingMassOfFibreStructure.lean#L74-L94

import Definitions.hex_5f.hex_2b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_ForPrimeFlagLattice
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_f4.hex_a3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GluingMassOfFibreStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical

theorem P2M_Formalism_MainNotions_BridgeLemma__sum_eq_sum_over_class_reps_17ffcd085110 {K V α : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
    [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (h : V →ₗ⋆[K] V →ₗ[K] K) (L : Submodule (𝓞 K) V)
    (reps : Finset (Submodule (𝓞 K) V)) (hreps : Formalism.ThetaLiftIndependence.IsClassReps h L reps) (s : Finset α)
    (c : α → Submodule (𝓞 K) V) (hc : ∀ a ∈ s, c a ∈ Formalism.HermitianLatticesTheory.genus h L) (w : α → ℝ) :
    ∑ a ∈ s, w a = ∑ M ∈ reps, ∑ a ∈ s.filter (fun a => ∃ g ∈ Formalism.HermitianLatticesTheory.isom h, Formalism.HermitianLatticesTheory.gmap g M = c a), w a := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«sum_eq_sum_over_class_reps» := P2M_Formalism_MainNotions_BridgeLemma__sum_eq_sum_over_class_reps_17ffcd085110
