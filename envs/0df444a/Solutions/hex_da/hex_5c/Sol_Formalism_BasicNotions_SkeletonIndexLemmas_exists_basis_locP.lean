-- Prove2me | solution 1 for Formalism.BasicNotions.SkeletonIndexLemmas.exists_basis_locP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T06:25:37.265036+00:00
-- url     : https://prove2.me/submissions/d3b6148d-8c6a-4c4f-b5e9-19b082cbf9d6

import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Theorems.hex_e2.hex_5d.Thm_Formalism_L2_Col_atW_restrictScalars
import Theorems.hex_32.hex_04.Thm_Formalism_L2_Col_exists_basis_atW


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.SkeletonIndexLemmas
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory
open scoped Formalism.L2.Col
variable {K : Type} [Field K] [NumberField K]
variable {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable {V' : Type} [AddCommGroup V'] [Module K V'] [Module (𝓞 K) V'] [IsScalarTower (𝓞 K) K V']
namespace Formalism.BasicNotions.SkeletonIndexLemmas
theorem _root_.solution (w : HeightOneSpectrum (𝓞 K)) {A : Submodule (𝓞 K) V} (hfg : A.FG)
    (hsp : Submodule.span K (A : Set V) = ⊤) {n : ℕ} (hn : Module.finrank K V = n) :
    ∃ bK : Module.Basis (Fin n) K V, localization₂ w.asIdeal (latOf (K := K) bK) = localization₂ w.asIdeal A := by
  obtain ⟨ι, _, b, bK, hb⟩ := Formalism.L2.Col.exists_basis_atW w hfg hsp
  have hcard : Fintype.card ι = n := by rw [← hn]; exact (Module.finrank_eq_card_basis bK).symm
  refine ⟨bK.reindex (Fintype.equivFinOfCardEq hcard), ?_⟩
  have hr : Set.range (bK.reindex (Fintype.equivFinOfCardEq hcard)) = Set.range bK := Module.Basis.range_reindex _ _
  unfold latOf
  rw [hr, ← Formalism.L2.Col.atW_restrictScalars, ← Formalism.L2.Col.atW_restrictScalars]
  congr 1
  unfold Formalism.L2.Col.atW
  rw [Submodule.span_span_of_tower]
  have h1 : Set.range bK = (Formalism.L2.Col.atW w A).subtype '' Set.range b := by
    rw [← Set.range_comp]; congr 1; funext i; exact hb i
  rw [h1, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  rfl
end Formalism.BasicNotions.SkeletonIndexLemmas
