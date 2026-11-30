-- Prove2me | solution 1 for GlobalTheory.VolumeUnfolding.rational_orbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:23:41.987606+00:00
-- url     : https://prove2.me/submissions/e6fcaf13-2c66-4008-8f02-f727197d5ee3

import Mathlib
import Definitions.hex_b2.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InfiniteCoordinateUnfold
import Definitions.hex_1f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InvariantRadonFibre
import Definitions.hex_0a.hex_66.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_AdelicUnitaryHaarMeasure
import Definitions.hex_b4.hex_73.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StabilizerLattices
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_7a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FundamentalDomainNeZero
import Definitions.hex_5b.hex_d4.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_FrameTransport
import Definitions.hex_04.hex_30.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnramBridgeHolds
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_a9.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCMFamHost
import Definitions.hex_01.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuotientIntegrationFormulaDiscreteSubgroupLeft
import Definitions.hex_fb.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LintegralTsumOrbitUnfoldStatement
import Definitions.hex_6d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBruhatFunctionOfClosedEmbeddingStatement
import Definitions.hex_05.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIsQuotientMeasureOfBruhatFunctionStatement
import Definitions.hex_6e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUnfoldingKernelLevelSubgroupBruhatStatement
import Definitions.hex_39.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsAdelicUnitaryComplementRangeStabiliserStatement
import Definitions.hex_6f.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FinPartInvSmulMemLatHatIffStabMulLevelStatement
import Definitions.hex_ee.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatHatStabiliserIffComplementFrameRelStatement
import Definitions.hex_33.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsClosedEmbeddingOfIsStabilizerEmbeddingUpqStatement
import Definitions.hex_92.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsComplementFrameCompatibleStabilizerEmbeddiStatement
import Definitions.hex_34.hex_13.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsMeasurableRealOrbitMapOfAdelicOrbitStatement
import Definitions.hex_11.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RationalVectorsSameLengthOneUnitaryOrbitStatement
import Definitions.hex_0c.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormAndSelfDualLatticeInFrameCoordsStatement
import Definitions.hex_c0.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MapRestrictLatticeStabiliserMeasureEqCompactDualStatement
import Definitions.hex_b5.hex_82.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryUnfoldingVolumeVectorStabilizer
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_18.hex_f6.Thm_GlobalTheory_Mem_VolExists_isCMExt
import Theorems.hex_e0.hex_f4.Thm_GlobalTheory_Mem_VolExists_isHermND
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_2d.hex_db.Thm_GlobalTheory_T_hermitian_form_and_selfDual_lattice_in_frame_coords
import Theorems.hex_33.hex_97.Thm_GlobalTheory_T_rational_vectors_same_length_one_unitary_orbit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice GlobalTheory.IndefiniteRowSideFullHecke.InfiniteCoordinateUnfold GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryHaarMeasure GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeStabilizers GlobalTheory.Mem.Vol GlobalTheory.Mem.VolExists
open scoped ENNReal TensorProduct
open GlobalTheory GlobalTheory.VolumeUnfolding
namespace GlobalTheory.VolumeUnfolding
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E]
    [Algebra F E] (cm : CMData F E) (W : HSpace E) (x : W.V) {β : E} (hx : W.hT x x = β) (hβ : β ≠ 0) :
    Function.Injective (fun x' : {x' : W.V // W.hT x' x' = β} => ratTup (F := F) (AF F) (coordTup W x'.1)) ∧
    ∀ y, y ∈ Set.range (fun x' : {x' : W.V // W.hT x' x' = β} => ratTup (F := F) (AF F) (coordTup W x'.1)) ↔
      ∃ γ ∈ ratPts (AF F) cm.sig W.gram, γ • ratTup (F := F) (AF F) (coordTup W x) = y := by
  have hd := (GlobalTheory.T.hermitian_form_and_selfDual_lattice_in_frame_coords F E cm W).1
  have hxx : hE cm.sig W.gram (coordTup W x 0) (coordTup W x 0) = β := (hd x x).trans hx
  obtain ⟨hw1, hw2⟩ := GlobalTheory.T.rational_vectors_same_length_one_unitary_orbit F E cm.sig (isCMExt cm) _ W.gram (isHermND cm W) (coordTup W x) (hxx ▸ hβ)
  refine ⟨fun a b hab => ?_, fun y => Iff.trans ⟨?_, ?_⟩ (hw2 y)⟩
  · exact Subtype.ext (W.frame.repr.injective (Finsupp.ext (congrFun (congrFun (hw1 hab) 0))))
  · rintro ⟨x', rfl⟩
    exact ⟨coordTup W x'.1, ((hd x'.1 x'.1).trans x'.2).trans hxx.symm, rfl⟩
  · rintro ⟨x', h1, rfl⟩
    have e : coordTup W (W.frame.equivFun.symm (x' 0)) = x' := by
      funext a i
      rw [Subsingleton.elim a 0]
      exact congrFun (W.frame.equivFun.apply_symm_apply (x' 0)) i
    refine ⟨⟨W.frame.equivFun.symm (x' 0), ?_⟩, congrArg _ e⟩
    rw [← e] at h1
    exact (hd _ _).symm.trans (h1.trans hxx)
end GlobalTheory.VolumeUnfolding
