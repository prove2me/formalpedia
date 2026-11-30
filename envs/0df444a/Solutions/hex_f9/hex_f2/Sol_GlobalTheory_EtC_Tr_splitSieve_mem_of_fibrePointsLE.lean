-- Prove2me | solution 1 for GlobalTheory.EtC.Tr.splitSieve_mem_of_fibrePointsLE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:37:10.795835+00:00
-- url     : https://prove2.me/submissions/11a690d4-1e06-4455-ae6b-b42d800664c5

import Mathlib
import Definitions.hex_c6.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FibrePointsLEId
import Definitions.hex_73.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitsFinitelyOverSchemeOfPullbackSndStatement
import Definitions.hex_95.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFibreFieldPointsCardLEOfIsFiniteIsAffineStatement
import Definitions.hex_2a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsEmptyOfFibreFieldPointsCardLEZeroStatement
import Definitions.hex_6a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitsFinitelyOverSchemeOfIsEmptyPullbackStatement
import Definitions.hex_69.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemEtaleTopologyOfPullbackFiniteEtaleStatement
import Definitions.hex_38.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitsPullbackSndOfSplitsDiagonalComplementStatement
import Definitions.hex_79.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FibreFieldPointsCardLEDiagonalComplementSecondPrStatement
import Definitions.hex_53.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DiagonalComplementSecondProjectionIsFiniteEtaleStatement
import Definitions.hex_58.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplittingSieveMemEtaleTopology
import Theorems.hex_68.hex_42.Thm_GlobalTheory_T_diagonalComplementSecondProjection_isFinite_etale
import Theorems.hex_ab.hex_e5.Thm_GlobalTheory_T_fibreFieldPointsCardLE_diagonalComplementSecondProjection
import Theorems.hex_43.hex_08.Thm_GlobalTheory_T_isEmpty_of_fibreFieldPointsCardLE_zero
import Theorems.hex_8c.hex_86.Thm_GlobalTheory_T_mem_etaleTopology_of_pullback_finite_etale
import Theorems.hex_b3.hex_c7.Thm_GlobalTheory_T_splitsFinitelyOverScheme_of_isEmpty_pullback
import Theorems.hex_af.hex_8d.Thm_GlobalTheory_T_splitsFinitelyOverScheme_of_pullback_snd
import Theorems.hex_9d.hex_ac.Thm_GlobalTheory_T_splits_pullbackSnd_of_splits_diagonalComplement


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.Tr
namespace GlobalTheory.EtC.Tr
theorem _root_.solution : ∀ (n : ℕ) {Z X : Scheme.{0}} (f : Z ⟶ X) [IsFinite f] [Etale f],
    FibrePointsLE f n → splitSieve f (𝟙 X) ∈ Scheme.etaleTopology X := by
  intro n
  induction n with
  | zero =>
    intro Z X f _ _ h
    have : IsEmpty Z := GlobalTheory.T.isEmpty_of_fibreFieldPointsCardLE_zero f h
    have hs : Splits f (𝟙 X ≫ 𝟙 X) := GlobalTheory.T.splitsFinitelyOverScheme_of_isEmpty_pullback f _ (Function.isEmpty (pullback.fst f (𝟙 X ≫ 𝟙 X)))
    have hmem : splitSieve f (𝟙 X) (𝟙 X) := ⟨X, 𝟙 X, 𝟙 X, hs, Category.id_comp _⟩
    rw [Sieve.id_mem_iff_eq_top] at hmem
    rw [hmem]; exact (Scheme.etaleTopology).top_mem X
  | succ n ih =>
    intro Z X f _ _ h
    obtain ⟨hfin, het⟩ := GlobalTheory.T.diagonalComplementSecondProjection_isFinite_etale f
    have hg := ih (diagComplHom f) (GlobalTheory.T.fibreFieldPointsCardLE_diagonalComplementSecondProjection f n h)
    refine GlobalTheory.T.mem_etaleTopology_of_pullback_finite_etale f _ ?_ (fun {V} v hv => ?_)
    · refine (Scheme.etaleTopology).superset_covering ?_ hg
      rintro V u ⟨W, w, v, hv, rfl⟩
      have h1 : Splits (pullback.snd f f) (v ≫ 𝟙 Z) := GlobalTheory.T.splits_pullbackSnd_of_splits_diagonalComplement f _ hv
      have h2 : Splits f ((v ≫ 𝟙 Z) ≫ f) := GlobalTheory.T.splitsFinitelyOverScheme_of_pullback_snd f f _ h1
      exact ⟨W, w, v ≫ f, by simpa using h2, by simp⟩
    · exact ⟨V, 𝟙 V, v, by simpa using GlobalTheory.T.splitsFinitelyOverScheme_of_isEmpty_pullback f v hv, Category.id_comp _⟩
end GlobalTheory.EtC.Tr
