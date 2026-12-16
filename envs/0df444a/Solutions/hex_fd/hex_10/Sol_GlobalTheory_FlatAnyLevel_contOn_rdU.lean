-- Prove2me | solution 1 for GlobalTheory.FlatAnyLevel.contOn_rdU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T22:01:33.782067+00:00
-- url     : https://prove2.me/submissions/a2c1ca8a-b648-49cc-9b70-48caf7bd2ee2

import Mathlib
import Definitions.hex_8e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CuspIso
import Definitions.hex_e2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WellChosen
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_b7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemSuppOnIffIdemMulOfNatural
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_03.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolSub0LeSpanShortGenUpto
import Definitions.hex_6a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuliLawsOfPrincipalLevelFieldOfDefinition
import Definitions.hex_12.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_UnfGroupContainsCongruenceUptoRootsOfUnity
import Definitions.hex_90.hex_72.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_BddSecCuspCongr
import Definitions.hex_66.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanExistenceEverywhere
import Definitions.hex_b2.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspFormPairQuotientHorizontalGenerator
import Definitions.hex_2d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionQuotientOfContinuousReading
import Definitions.hex_f1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOnReadingIntegerExponentSection
import Definitions.hex_64.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspSectionAnnihilator
import Definitions.hex_66.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroCuspFormParallelWeightEachComponent
import Definitions.hex_f1.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroScalarWeightCuspFormComponent
import Definitions.hex_59.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HorizontalGeneratorZpowMulCuspFormMemSpan
import Definitions.hex_b1.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDominantWeightShiftFlatLineDet
import Definitions.hex_97.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicRestrictionSubalgebraFrameDomainIsDom
import Definitions.hex_26.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutingMultiplierEqConstSmulGenerator
import Definitions.hex_67.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegerExponentSectionEqZeroOfIncreasingFlag
import Definitions.hex_a4.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroCuspSectionLargeEvenScalarWeightStatement
import Definitions.hex_8a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlatWeightInvertiblePair
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_a5.hex_be.Thm_GlobalTheory_CompHt_IsImageDeg_pos
import Theorems.hex_40.hex_e9.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_continuousOn
import Theorems.hex_9f.hex_b9.Thm_GlobalTheory_FlatDegreeCompare_IsUnder_pos
import Theorems.hex_dd.hex_62.Thm_GlobalTheory_IncrZero_secZ_eq_zero_of_lt
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_3e.hex_56.Thm_GlobalTheory_ReadCont_differentiableOn_rdU_of_antitone
import Theorems.hex_74.hex_ee.Thm_GlobalTheory_ShFam_FinalTheorems_unf
import Theorems.hex_a3.hex_46.Thm_GlobalTheory_ShFam_UnfFam_unf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlatAnyLevel
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt
  GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ}
namespace GlobalTheory.FlatAnyLevel
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (r : ℕ) (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r), NeatUnf U → ∀ (e : Ix Dw → ℤ), e none = 0 → ∀ s ∈ secZ Xo c e, ∀ σ, GoodEmb c σ → ∀ k, ContinuousOn (rdU (U σ) s k) ((U σ).X k).dom := by
  intro E _ _ _ H Dw l Xo c r U hL e he0 s hs σ hσ k
  by_cases hanti : ∀ τ (i j : Fin (Dw.mult τ)), i ≤ j → e (some ⟨τ, j⟩) ≤ e (some ⟨τ, i⟩)
  · exact (GlobalTheory.ReadCont.differentiableOn_rdU_of_antitone (hL.unf σ hσ) hL.pos he0 hanti hs k).continuousOn
  · push_neg at hanti
    obtain ⟨τ, i, j, hij, hlt⟩ := hanti
    have hij' : i < j := lt_of_le_of_ne hij (by rintro rfl; exact lt_irrefl _ hlt)
    rw [GlobalTheory.IncrZero.secZ_eq_zero_of_lt E H Dw l Xo c e τ i j hij' hlt s hs, map_zero]
    exact continuousOn_const
end GlobalTheory.FlatAnyLevel
