-- Prove2me | Theorems.hex_24.hex_a6.Thm_GlobalTheory_HeckeLocN_ndSpec_exists
-- name    : GlobalTheory.HeckeLocN.ndSpec_exists
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T10:00:39.864952+00:00
-- url     : https://prove2.me/theorems/24a656d5-2d9c-5ba6-9ac0-9b7f8e620928
-- title:
--   Hecke Loc N: nd Spec exists
-- statement:
--   The Hecke Loc N construction uses the nd Spec exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SideRationalEigenData.lean#L119-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SideRationalEigenData.lean#L119-L201

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_8e.hex_d4.Def_Formalism_LocalToGlobal_NumberFieldFamilies_IsLocalizedOfSpan
import Definitions.hex_20.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptySpec
import Definitions.hex_77.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeGeneratorPlacesOutsideLevelOfStableStatement
import Definitions.hex_aa.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjugateSplitPlaceAndUniformizerStatement
import Definitions.hex_7f.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoefficientLinearLiftDoubleCosetOperatorsStatement
import Definitions.hex_d7.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftedHeckeOperatorsAtGeneratorsCommuteStatement
import Definitions.hex_66.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicFiniteExtContainingAllHeckeEigenvalueStatement
import Definitions.hex_a8.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicFiniteExtContainingCoeffFieldAndNumbeStatement
import Definitions.hex_6b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalBridgesAtPlacesOverResidueCharOfLargeCoeffStatement
import Definitions.hex_bd.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTwistRingMapLargeCoefficientRingsStatement
import Definitions.hex_de.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeStandardFactsOnLocalisationBaseStatement
import Definitions.hex_23.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalLocalisationSpaceAllStatement
import Definitions.hex_cd.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistCharacterValuesIntegralUnitsAtPlaceStatement
import Definitions.hex_0b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistConductorsOverRealPlacesAndConjStableStatement
import Definitions.hex_a0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypePrimePlacesIsSplitPlaceStatement
import Definitions.hex_24.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalisationHeckeRingIsLocalRingStatement
import Definitions.hex_89.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeOperatorIntegralOnLatticeAtTwistedPlacesStatement
import Definitions.hex_5e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceDoubleCosetOperatorSemisimpleTypeSpaceStatement
import Definitions.hex_69.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeOperatorsOnLocalisationSpaceSemisimpleStatement
import Definitions.hex_74.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeRingActsFaithfullyOnLocalisedLatticeStatement
import Definitions.hex_d1.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeRingActsOnLatticeAsOperatorsStatement
import Definitions.hex_cb.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeEigenspaceNeBotEveryLocalisationPointStatement
import Definitions.hex_f7.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeBaseChangeFreeOverLocalisationCoeffRingStatement
import Definitions.hex_9e.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistCharacterRamifiedAtConductorTrivialAboveLStatement
import Definitions.hex_90.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalisationGaloisCharacterContinuousStatement
import Definitions.hex_b1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideRationalEigenData
import Theorems.hex_8a.hex_06.Thm_Formalism_FourierDecayAlt_P_A6x7_big
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_68.hex_a6.Thm_Formalism_MainNotions_LemmaBAlt_B2_Dat_low
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_da.hex_a8.Thm_GlobalTheory_Fc_Row0_row
import Theorems.hex_09.hex_35.Thm_GlobalTheory_Fc_RowE_row
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_f1.hex_a7.Thm_GlobalTheory_ZH_ClosLift_big
import Theorems.hex_6c.hex_98.Thm_GlobalTheory_ZH_TestMap_big
import Theorems.hex_27.hex_d3.Thm_GlobalTheory_ZH_TorsCrd_big
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.BaseC GlobalTheory.HeckeLocN
noncomputable section
open GlobalTheory GlobalTheory.HeckeLocN
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

theorem GlobalTheory.HeckeLocN.ndSpec_exists : GlobalTheory.Published.GlobalArtinReciprocity → HeckeStdPlain → ∀ (D : D7) (cf : CharFrame D) (jE : D.host.E →+* Qb) (A : SideA D cf jE) (low : Finset ℕ) (Pq : HeightOneSpectrum (𝓞 (maximalRealSubfield D.host.E)) → PlE D.host) (S : RatDat D.ntw) (hL : ∀ j, ℕ → PlE D.host → Module.End D.what₂.LL (S.WL j)) (eig : ℕ → D.what₂.FT → ℕ → PlE D.host → ↥D.LL0) (θ : ∀ kk : Fin 2, Multiplicative (ZMod (D.host.g kk)) →* (↥D.LL0)ˣ) (Bs : SideB D cf A.row low Pq S hL eig θ) (M : MtFam D) (C : NChoice D) (tp : TupTied D cf C), ChoiceSide D cf M Bs.exp C tp → MtInput D M tp.tup C.Q → (∀ x : D.LL0, star (x : D.what₂.LL) ∈ D.LL0) → (∀ j g, ∃ z : ℤ, eExp D j g = z) → (∀ v, v ∈ placesOver D.host.E D.host.pde ∨ v ∈ placesOver D.host.E D.host.pde' → IsSplitPl D.host v) → GlobalTheory.RowTie.ChebSplit D.nd → (Function.Injective D.what₂.OtoLL ∧ ∃ F : Subfield D.what₂.LL, ∀ x, x ∈ D.what₂.OtoLL.range ↔ x ∈ F ∧ IsIntegral ℤ x) → (∀ w, D.what₂.muAt w ≠ D.what₂.mu0 → (tp.psi w).ValuesIn 0 D.what₂.embLL) → ∀ big : D.what₂.places.Pl → Finset ℂ, ∃ (X : LocNd (lay0 D)) (T : LocTw X), Nonempty (NdSpec A.pl M C big X T) := by sorry
