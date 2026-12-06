-- Prove2me | solution 1 for GlobalTheory.SeeConjReord.level_eq_of_reord
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:55:03.871646+00:00
-- url     : https://prove2.me/submissions/f2cb1f33-8dfa-43f7-bd1a-01925d932313

import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_32.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFrameReorderingLevelData
import Theorems.hex_5c.hex_c3.Thm_GlobalTheory_SeeConjReord_mem_levelSubgroup_principalDatum_iff
import Theorems.hex_41.hex_02.Thm_GlobalTheory_SeeConjReord_principalRowLevelCharacter_trivial
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
section Fin
variable {κ : Type} [CommRing κ] {n : ℕ}
end Fin
end Formalism.L2.DIV
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SeeConjReord
open Matrix Formalism.L2.Herm
variable {D : D7}
theorem solution {T : Type} (Lc : LevCh D T) (P P' : LevelP Lc.Pg D.R.r ℂ) (π : Equiv.Perm (Fin D.R.r))
    (hH : ∀ g, g ∈ P.H ↔ reord π g ∈ P'.H) (hchi : ∀ g hg hg', P.chi ⟨g, hg⟩ = P'.chi ⟨reord π g, hg'⟩)
    (β₂ β₃ : GL (Fin (Yc D 0).rank) (EAf D)) (hSt : St β₂ = St β₃)
    (hkey : ∀ x, reord π (r0 Lc β₂ x) = r0 Lc β₃ x) (κ : GA D (Yc D 0)) :
    (κ ∈ levS (Yc D 0) β₂ (Lc.dat0 P) ↔ κ ∈ levS (Yc D 0) β₃ (Lc.dat0 P')) ∧
      levChi (Yc D 0) β₂ (Lc.dat0 P) κ = levChi (Yc D 0) β₃ (Lc.dat0 P') κ := by
  refine ⟨?_, ?_⟩
  · rw [mem_levelSubgroup_principalDatum_iff, mem_levelSubgroup_principalDatum_iff, hSt, hH, hkey]
  · rw [principalRowLevelCharacter_trivial, principalRowLevelCharacter_trivial]
    by_cases hg : r0 Lc β₂ (finE (Yc D 0) κ) ∈ P.H
    · have hg' : r0 Lc β₃ (finE (Yc D 0) κ) ∈ P'.H := by
        rw [← hkey]
        exact (hH _).1 hg
      have e : (⟨reord π (r0 Lc β₂ (finE (Yc D 0) κ)), (hH _).1 hg⟩ : P'.H) = ⟨r0 Lc β₃ (finE (Yc D 0) κ), hg'⟩ :=
        Subtype.ext (hkey _)
      rw [extendOne_of_mem _ hg, extendOne_of_mem _ hg', hchi _ hg ((hH _).1 hg), e]
    · have hg' : r0 Lc β₃ (finE (Yc D 0) κ) ∉ P'.H := by
        rw [← hkey]
        exact fun h => hg ((hH _).2 h)
      unfold ext1
      rw [dif_neg hg, dif_neg hg']
