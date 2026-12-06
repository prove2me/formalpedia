-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnfoldCut.measure_inter_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:37:59.017636+00:00
-- url     : https://prove2.me/submissions/3eee46c8-6206-4b8b-92f6-b085d842ad18

import Mathlib
import Definitions.hex_6f.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_OnlyIsotropic
import Definitions.hex_0f.hex_5a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotVanish
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_35.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfAdelicFourierSeparatingCharsVanish
import Definitions.hex_39.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteTwConjOfIsTest
import Definitions.hex_e1.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralTsumEnormNeTop
import Definitions.hex_2a.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OnlyStableSubspaces
import Definitions.hex_fa.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_T2SpaceAdelicGLCmField
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_2d.hex_73.Thm_GlobalTheory_SecRingIso_mem_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB
open scoped Pointwise ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldCut
variable {D G : Type} [Group D] [Group G]
namespace GlobalTheory.CompanionTheory.UnfoldCut
theorem _root_.solution [MeasurableSpace G] [MeasurableMul G] [Countable D] {ι : D →* G}
    {μ : Measure G} [μ.IsMulLeftInvariant] {F S C : Set G}
    (hF : IsFundamentalDomain ι.range F μ) (hSC : S ⊆ (ι.range : Set G) * C) :
    μ (S ∩ F) ≤ μ C := by
  haveI : Countable ι.range := (Set.countable_range ι).to_subtype
  rw [hF.measure_eq_tsum C]
  refine le_trans (measure_mono ?_) (measure_iUnion_le _)
  rintro x ⟨hx, hxF⟩
  obtain ⟨a, ha, c, hc, rfl⟩ := Set.mem_mul.1 (hSC hx)
  exact Set.mem_iUnion.2 ⟨⟨a, ha⟩, ⟨c, hc, rfl⟩, hxF⟩
end GlobalTheory.CompanionTheory.UnfoldCut
