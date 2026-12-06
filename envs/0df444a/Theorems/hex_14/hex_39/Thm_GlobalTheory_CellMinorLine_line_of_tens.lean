-- Prove2me | Theorems.hex_14.hex_39.Thm_GlobalTheory_CellMinorLine_line_of_tens
-- name    : GlobalTheory.CellMinorLine.line_of_tens
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:48:00.269161+00:00
-- url     : https://prove2.me/theorems/1439a1c6-02af-5118-a4de-eacea9885e4e
-- title:
--   Cell Minor Line: line of tens
-- statement:
--   The Cell Minor Line construction uses the line of tens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FirstNormAddSubsetIndicatorLe.lean#L180-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FirstNormAddSubsetIndicatorLe.lean#L180-L304

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_c5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorMomentEstimate
import Definitions.hex_9c.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilySetupBesselGrowth
import Definitions.hex_87.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AbsCoordLeOfLOneNormLe
import Definitions.hex_e9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NumericalFamilyShapeGaps
import Definitions.hex_0c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HaarEqSmul
import Definitions.hex_0d.hex_03.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorDecompositionInjectiveParameters
import Definitions.hex_7f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PieriTensorDecomposition
import Definitions.hex_f1.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsFRepExteriorPowerStandardRep
import Definitions.hex_7c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesUnitarySmoothBasic
import Definitions.hex_9b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LenEqOfUnitriangular
import Definitions.hex_88.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieIsHaarOnUnipotentRadicalStatement
import Definitions.hex_9c.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuotientMeasureAeMemAndMeasurableBesselModel
import Definitions.hex_04.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselPeriodPositivityStatement
import Definitions.hex_aa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TorusNormaliserBessel
import Definitions.hex_91.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockProjectionBesselStatement
import Definitions.hex_15.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudesRelevantCellMonomialRepStatement
import Definitions.hex_5c.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselMapPairingBoundStatement
import Definitions.hex_5a.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryTorusScaleBesselCharacter
import Definitions.hex_40.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TorusCommutesWithUnipotentStatement
import Definitions.hex_4b.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MomentPieriNumericsOfSizeHypsStatement
import Definitions.hex_2a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FormalDegreeProportional
import Definitions.hex_10.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DegreeNearParameterBoundStatement
import Definitions.hex_7d.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeSizeConsequencesOfWordIndependentHyps
import Definitions.hex_51.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassBoundLowTypesAltBis
import Definitions.hex_bc.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PairingEqLeadingMinor
import Definitions.hex_54.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagWedgeFixedAndLengthEqProdDistancesStatement
import Definitions.hex_68.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FirstNormAddSubsetIndicatorLe
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp GlobalTheory.Amp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CellMinorLine
open GlobalTheory.BesselMove
variable {k r q0 : ℕ}
set_option maxHeartbeats 1000000

theorem GlobalTheory.CellMinorLine.line_of_tens (hH : Hyps) (hKF : AmpKF) (hCC : CellConv) (D : D7) {τ w w' θ} {W : LocW D.R.k D.R.rS}
    [CompleteSpace W.Wp] [CompleteSpace W.Wq] (hcd : cdScaleTie D)
    (hθ : 0 < θ) (hka : 0 < D.host.ka / gg D) (hT : 0 < Tr D w) (hT' : 0 < Tr D w') (hW : GoodW D τ w w' θ W)
    {lam : Fin (2 * D.R.rS + D.R.k + 1) → ℝ} {A₀ : LocS W} (hA₀ : GoodS D lam A₀) {l : ℕ} (hl : l ≤ D.R.rS + 1)
    {lamI : Sub (2 * D.R.rS + D.R.k + 1) l → Fin (2 * D.R.rS + D.R.k + 1) → ℝ}
    {AI : Sub (2 * D.R.rS + D.R.k + 1) l → LocS W} {gd : Sub (2 * D.R.rS + D.R.k + 1) l → Prop}
    (hAI : ∀ I, gd I → GoodS D (lamI I) (AI I)) {h : ℝ} {R : Rep D.R.k D.R.rS} (hR : R = ⟨A₀.H, A₀.σ⟩)
    {RI : Sub (2 * D.R.rS + D.R.k + 1) l → Rep D.R.k D.R.rS} (hRI : ∀ I, gd I → RI I = ⟨(AI I).H, (AI I).σ⟩)
    (hDS : R.IsDS (epsSH D.R) lam) (hg : GapAtLeast (epsSH D.R) lam h)
    (hDI : ∀ I, (RI I).IsDS (epsSH D.R) (lamI I) ∧ GapAtLeast (epsSH D.R) (lamI I) h)
    (hok : Formalism.FourierDecayAlt.ThreeDimData.GapOK D.R.k D.R.rS h) (hgc : GapCell D.R.k D.R.rS h) {io pr ep}
    (hTH : TensH (cmp l) (cmp l (Hpk D.R.k D.R.rS)) R RI io pr ep)
    {B : R.H → W.Wp} {B' : R.H → W.Wq} {BI : ∀ I, (RI I).H → W.Wp} {BI' : ∀ I, (RI I).H → W.Wq}
    (b1 : PI.BesselMapUniq.IsBesselMapSm (k := D.R.k) (r := D.R.rS) W.z (psiS D W.z) R.σ W.π B)
    (b2 : PI.BesselMapUniq.IsBesselMapSm (k := D.R.k) (r := D.R.rS) W.z' (psiS D W.z') R.σ W.π' B')
    (e1 : ∀ x ∈ R.sm, ∀ v ∈ R.TK, Formalism.FourierDecayAlt.ThreeDimData.be W.z
      ((2 * D.host.ka / ((D.host.g 0 : ℝ) * (D.host.g 1 : ℝ)) : ℝ) : ℂ) W.π R.σ W.μW W.μN x v =
        (innerSL ℂ (B v)).smulRight (B x))
    (e2 : ∀ x ∈ R.sm, ∀ v ∈ R.TK, Formalism.FourierDecayAlt.ThreeDimData.be W.z'
      ((2 * D.host.ka / ((D.host.g 0 : ℝ) * (D.host.g 1 : ℝ)) : ℝ) : ℂ) W.π' R.σ W.μW' W.μN x v =
        (innerSL ℂ (B' v)).smulRight (B' x))
    (bI1 : ∀ I, PI.BesselMapUniq.IsBesselMapSm (k := D.R.k) (r := D.R.rS) W.z (psiS D W.z) (RI I).σ W.π (BI I))
    (bI2 : ∀ I, PI.BesselMapUniq.IsBesselMapSm (k := D.R.k) (r := D.R.rS) W.z' (psiS D W.z') (RI I).σ W.π' (BI' I))
    (eI1 : ∀ I, ∀ x ∈ (RI I).sm, ∀ v ∈ (RI I).TK, Formalism.FourierDecayAlt.ThreeDimData.be W.z
      ((2 * D.host.ka / ((D.host.g 0 : ℝ) * (D.host.g 1 : ℝ)) : ℝ) : ℂ) W.π (RI I).σ W.μW W.μN x v =
        (innerSL ℂ (BI I v)).smulRight (BI I x))
    (eI2 : ∀ I, ∀ x ∈ (RI I).sm, ∀ v ∈ (RI I).TK, Formalism.FourierDecayAlt.ThreeDimData.be W.z'
      ((2 * D.host.ka / ((D.host.g 0 : ℝ) * (D.host.g 1 : ℝ)) : ℝ) : ℂ) W.π' (RI I).σ W.μW' W.μN x v =
        (innerSL ℂ (BI' I v)).smulRight (BI' I x))
    {κ₀ κ₁ : Sub (2 * D.R.rS + D.R.k + 1) l → ℂ}
    (hκ : ∀ I, ∀ v ∈ R.sm,
      BI I (∑ c, pr I c (tm R (wedge fun a : Fin l => fvec D.R.k D.R.rS W.z (Fin.castLE hl a)) v c)) = κ₀ I • B v ∧
      BI' I (∑ c, pr I c (tm R (wedge fun a : Fin l => fvec D.R.k D.R.rS W.z' (Fin.castLE hl a)) v c)) = κ₁ I • B' v)
    (hz : ∀ I, ¬ gd I → κ₀ I = 0 ∨ κ₁ I = 0) {d : ℝ} {dI : Sub (2 * D.R.rS + D.R.k + 1) l → ℝ} (hd0 : 0 < d)
    (hdI0 : ∀ I, 0 < dI I) (hd : ∀ v : R.H, v ≠ 0 → PI.BesselPeriodGGP.fdegH W.μG R.σ v = d)
    (hdI : ∀ I, ∀ v : (RI I).H, v ≠ 0 → PI.BesselPeriodGGP.fdegH W.μG (RI I).σ v = dI I) :
    ∃ a : Sub (2 * D.R.rS + D.R.k + 1) l → ℂ, (∀ I, ¬ gd I → a I = 0) ∧
      (∀ I, ‖a I‖ ≤ Real.sqrt (d / dI I) * (‖κ₀ I‖ * ‖κ₁ I‖)) ∧
      ∀ μsec (K : ℝ), 0 < K → MMv D w w' A₀ μsec = ENNReal.ofReal (K / A₀.deg) →
        (∀ I, gd I → MMv D w w' (AI I) μsec = ENNReal.ofReal (K / (AI I).deg)) →
        ∀ γ p, RelPt D W.z W.z' γ p → ∀ θ' : ℝ, 0 < θ' → ∀ νR, RMeas D W γ θ' νR →
          DminN W.z W.z' γ l • jhUnit D w w' A₀ μsec νR γ = ∑ I, a I • jhUnit D w w' (AI I) μsec νR γ := by sorry
