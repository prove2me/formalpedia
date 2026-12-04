-- Prove2me | solution 1 for Formalism.L2.SG.TheoremS.pbApplied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T14:32:08.543558+00:00
-- url     : https://prove2.me/submissions/23879cb3-4488-48be-9108-195825c5a446

import Mathlib
import Definitions.hex_9c.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ParametersTermRelations
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_ad.hex_27.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GrowthOfBasic
import Definitions.hex_55.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondDerivativeHolds
import Definitions.hex_b9.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermExpansionMatrixFunction
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_5d.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TheoremS
import Theorems.hex_e1.hex_f9.Thm_Formalism_FourierDecayAlt_P_GrowthPolynomialOperator_t_AxiomsOfLocalModel
import Theorems.hex_bd.hex_41.Thm_Formalism_FourierDecayAlt_P_GrowthPolynomialOperator_t_EqualIota
import Theorems.hex_3b.hex_73.Thm_Formalism_FourierDecayAlt_P_GrowthPolynomialOperator_t_EtaZero
import Theorems.hex_fe.hex_7f.Thm_Formalism_FourierDecayAlt_P_GrowthPolynomialOperator_t_LatticeLink
import Theorems.hex_4d.hex_42.Thm_Formalism_FourierDecayAlt_P_GrowthPolynomialOperator_t_MainRow
import Theorems.hex_e5.hex_ee.Thm_Formalism_FourierDecayAlt_P_GrowthPolynomialOperator_t_NGExponent
import Theorems.hex_47.hex_6b.Thm_Formalism_FourierDecayAlt_P_GrowthPolynomialOperator_t_NumDens
import Theorems.hex_8b.hex_e2.Thm_Formalism_FourierDecayAlt_P_GrowthPolynomialOperator_t_NumExp
import Theorems.hex_19.hex_0c.Thm_Formalism_FourierDecayAlt_P_GrowthPolynomialOperator_t_NumLoops
import Theorems.hex_3c.hex_b2.Thm_Formalism_FourierDecayAlt_P_GrowthPolynomialOperator_t_NumNG
import Theorems.hex_08.hex_48.Thm_Formalism_FourierDecayAlt_P_GrowthPolynomialOperator_t_NumPrice
import Theorems.hex_23.hex_e8.Thm_Formalism_FourierDecayAlt_P_GrowthPolynomialOperator_t_PairBound
import Theorems.hex_16.hex_ee.Thm_Formalism_FourierDecayAlt_P_GrowthPolynomialOperator_t_PairBoundAbstract
import Theorems.hex_4f.hex_60.Thm_Formalism_FourierDecayAlt_P_GrowthPolynomialOperator_t_PairBoundFromLocal
import Theorems.hex_21.hex_b8.Thm_Formalism_FourierDecayAlt_P_GrowthPolynomialOperator_t_PairSplit
import Theorems.hex_8a.hex_6c.Thm_Formalism_FourierDecayAlt_P_GrowthPolynomialOperator_t_PriceOfIota
import Theorems.hex_b7.hex_c3.Thm_Formalism_FourierDecayAlt_P_GrowthPolynomialOperator_t_SubFamily
import Theorems.hex_14.hex_29.Thm_Formalism_FourierDecayAlt_P_HilbertSchmidtNorm_globalCores
import Theorems.hex_fb.hex_70.Thm_Formalism_FourierDecayAlt_P_HilbertSchmidtNorm_localCores
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_22.Thm_Formalism_FourierDecayAlt_P_lattice_average_induction


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TheoremS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.TheoremS
theorem _root_.solution : ∀ C₄ Cthr : ℝ, 1 ≤ C₄ →
    ∃ CA C : ℝ, Cthr ≤ CA ∧ 1 ≤ CA ∧ 0 ≤ C ∧ C ≤ CA ∧
    ∀ (C0 CG CDel cT Cb : ℝ), 1 ≤ C0 → 0 ≤ CG → 4 < CDel → 0 < cT → 0 < Cb → 1 < cT * Cb →
    ∃ k0 : ℕ, ∀ (E W : Type) [Field E] [NumberField E] [IsCMField E] (D : TB.Data E W)
      (e : Fin D.f ≃ InfinitePlace E) (G : Sz.Glob (InfinitePlace E)) (bb Cp Cf Th : ℝ)
      (de de' : ℕ → ℝ) (T T' : ℕ) (du du' : ℝ) (l : ℕ),
      k0 ≤ G.k → J.SzHyp G CA C0 CG CDel cT Cb bb Cp Th de de' T T' du du' l →
      16 ≤ Sz.cExp CDel cT Cb * Cf → Cf * Real.log bb ≤ G.f * Real.log G.k →
      S6.Unram E → J.Inst D e G CA de de' T T' l → PB.LocalModel D →
      ∀ (jn : ℝ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (Vt : TB.Pt E → H) (c : ℕ → TB.Pt E → ℂ) (sd : ℝ),
        PB.RealInputs D C₄ jn Vt → PB.DensInput G.k G.r G.f sd →
        ∀ (P : Type) [Fintype P] (B : S3.MassData P), PB.RowsInput D sd Vt c B → PB.MassDataHyp B →
          PB.EnergyLink B jn sd C Th D.r D.f →
          ∀ (τ Rw I HS H₁ : Type) [Fintype I] [NormedAddCommGroup HS] [InnerProductSpace ℂ HS]
            [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
            (X : PB.Terms τ Rw I HS H₁) (c5 Cn : ℝ),
            PB.Link X B G de T du du' → PB.SplitInputs X B.tt →
            PB.SizeNumbers G.k G.r G.f bb G.g1 G.g2 c5 Cn →
            X.RowBig (Real.exp (-(c5 * G.k * G.f * Real.log G.k))) (du * du' / (G.size de T du).Dstar) →
            X.RowNotScalar (Real.exp (-(c5 * G.k * G.f * Real.log G.k)))
              (du * du' / (G.size de T du).Dstar) →
            X.RowNG (((2 : ℝ) ^ (G.k - 2 * G.r - 5))⁻¹ *
              Real.exp (Cn * ((2 * G.r + 2 : ℕ) : ℝ) ^ 5 * G.f * Real.log bb))
              (du * du' / (G.size de T du).Dstar) →
            ‖X.K0‖ ^ 2 ≤ (1 + (bb ^ 6)⁻¹) * (du * du' / (G.size de T du).Dstar) := by
  open Formalism.FourierDecayAlt.P.GrowthPolynomialOperator in
  exact t_PairBoundFromLocal t_MainRow t_PairBound Formalism.FourierDecayAlt.P.HilbertSchmidtNorm.localCores
    Formalism.FourierDecayAlt.P.HilbertSchmidtNorm.globalCores t_LatticeLink t_AxiomsOfLocalModel Formalism.FourierDecayAlt.P.lattice_average_induction
    t_PairBoundAbstract t_PriceOfIota t_EqualIota t_PairSplit t_SubFamily t_NumPrice t_NumExp
    t_NumDens t_NumLoops t_NumNG t_NGExponent t_EtaZero
end Formalism.L2.SG.TheoremS
