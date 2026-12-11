-- Prove2me | solution 1 for GlobalTheory.Core.Mi.MemMatch.column_mem_K_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T20:59:22.423354+00:00
-- url     : https://prove2.me/submissions/b8fd96c7-43aa-4ebe-9467-e8f71e6b96d5

import Mathlib
import Definitions.hex_96.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsPatOne
import Definitions.hex_99.hex_06.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_BesselCompatibility
import Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombAtSingleZero
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_a2.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRatDatum
import Definitions.hex_ac.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RestrictedBlockUnipotentSymmetric
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_2a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalGroupElementsJacobiBessel
import Definitions.hex_81.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PinnedLocalGroupsHaveLevelStatement
import Definitions.hex_5c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SecondModelFinitePartFrameActionMatrixStatement
import Definitions.hex_03.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelSubgroupConjFiniteMovesFrame
import Definitions.hex_dc.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittAnisotropicGroupNormalizesFlagUnipotent
import Definitions.hex_43.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumPowersUnramifiedEtaTilde
import Definitions.hex_89.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChartNonempty
import Definitions.hex_59.hex_66.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_NLevelHolds
import Definitions.hex_57.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsTransportAdelicCorrection
import Definitions.hex_86.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselColumnFormCentralTranslation
import Definitions.hex_5f.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjugateSymmetricUnipotentPatternStatement
import Definitions.hex_ed.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceReductionsConjOfNestedFrameStabilisersStatement
import Definitions.hex_52.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsReductionIffPatternStatement
import Definitions.hex_78.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ReductionUniqueOfMaximalStatement
import Definitions.hex_bc.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelZeroTypeFrameLocalityStatement
import Definitions.hex_4c.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TypeFrameConjugationDecompositionStatement
import Definitions.hex_b6.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OffTypePinnedLocalGroups
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_15.hex_41.Thm_GlobalTheory_Core_Mi_unitaryAdelicPointFiniteMatrix_base_space_mul
import Theorems.hex_9f.hex_3e.Thm_GlobalTheory_SplitCentral_hmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_27.hex_06.Thm_GlobalTheory_T_secondModel_finitePart_frameActionMatrix
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.Core.Rk GlobalTheory.Core.Mi
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Mi GlobalTheory.Core.Mi.MemMatch
namespace GlobalTheory.Core.Mi.MemMatch
theorem _root_.solution {D : D7} {u : D.what₂.Word} {F₀ : ∀ u, Formalism.L2.Forms.Forms0 D u} (S : STrue D F₀) (d : GlobalTheory.SeeSaw.Dat D u)
    (h0 : 0 + 2 * D.R.rS + 2 = D.R.m) (hE : IdE S.X) (hX : LevX (F₀ u) d h0) (B : SBes S.X S.inst u d.c.ψ (D.sp.X 0))
    (hA : B.Adapted (S.tr u).wt) {a₀ : GA D (D.sp.X 0)} (ha₀ : IsTransportAdelicCorrection (S.tr u) a₀) {h : GA D (D.sp.X 0)}
    (hf : h ∈ GfC (D.sp.X 0))
    (hl : (d.t 0)⁻¹ * embA (d.bes 0 D.R.rS h0).d (d.bes 0 D.R.rS h0).o h * d.t 0 ∈ d.lev 0) :
    (S.X.xu u)⁻¹ * (iotaX S.X S.inst (embA B.d B.o (a₀ * h * a₀⁻¹))).2 * S.X.xu u ∈ S.X.K2 := by
  let φ : GA D (D.sp.X 0) → Formalism.UG.UPts (Formalism.L2.Forms.sigD D) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _))
      (FiniteAdeleRing (𝓞 D.host.F) D.host.F) := fun a =>
    ⟨GlobalTheory.AdForm.Model.finGL (D.sp.X 0) (Formalism.L2.Forms.rankN D 0 (Nat.zero_le _)) a,
      GlobalTheory.AdForm.Model.finGL_mem (D.sp.X 0) (Formalism.L2.Forms.rankN D 0 (Nat.zero_le _)) a⟩
  have hmul : ∀ a b, φ (a * b) = φ a * φ b := fun a b => Subtype.ext (Units.ext (unitaryAdelicPointFiniteMatrix_base_space_mul a b))
  have e0 : φ a₀ = (S.tr u).h0 := Subtype.ext (Units.ext ha₀.2)
  have e1 : (S.tr u).h0⁻¹ * φ (a₀ * h * a₀⁻¹) * (S.tr u).h0 = φ h := by
    rw [← e0, mul_assoc, ← hmul, inv_mul_cancel_right, hmul, inv_mul_cancel_left]
  have hU := (hX h hf (φ h) rfl).1.2 hl
  have hR := GlobalTheory.T.secondModel_finitePart_frameActionMatrix D S.X S.inst u d.c.ψ B (F₀ u) (S.tr u) hE hA (a₀ * h * a₀⁻¹)
  have := ((S.lev u).2 (B.toH (a₀ * h * a₀⁻¹)).2 (φ (a₀ * h * a₀⁻¹)) hR).1.2 (by rw [e1]; exact hU)
  exact this
end GlobalTheory.Core.Mi.MemMatch
