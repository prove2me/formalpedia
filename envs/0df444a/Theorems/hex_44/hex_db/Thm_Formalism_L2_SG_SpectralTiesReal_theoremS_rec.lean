-- Prove2me | Theorems.hex_44.hex_db.Thm_Formalism_L2_SG_SpectralTiesReal_theoremS_rec
-- name    : Formalism.L2.SG.SpectralTiesReal.theoremS_rec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T14:18:52.402845+00:00
-- url     : https://prove2.me/theorems/44db6ad4-f07e-570e-90ee-2d41a1158299
-- title:
--   Spectral Ties Real: theorem S rec
-- statement:
--   The Spectral Ties Real construction uses the theorem S rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/SpectralTiesReal.lean#L147-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/SpectralTiesReal.lean#L147-L239

import Mathlib
import Definitions.hex_5d.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TheoremS
import Definitions.hex_d0.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NormalizingConstantEq
import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_f9.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataForm
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Definitions.hex_17.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowDict
import Definitions.hex_f6.hex_8f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ColDict
import Definitions.hex_c0.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingNumericalData
import Definitions.hex_ea.hex_05.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DegreeRatioFormulaStatement
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_1d.hex_e3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_SpectralTiesReal
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_c6.hex_13.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_X0
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_57.hex_63.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_mem
import Theorems.hex_23.hex_1f.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Interl_size
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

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
open Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.SpectralTiesReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.AdBridge Formalism.L2.SG.CntLocal Formalism.L2.SG.DataInst

theorem Formalism.L2.SG.SpectralTiesReal.theoremS_rec
    (hLMA : ∀ D : D7, LocalModelAt D) (hDIA : ∀ D : D7, Formalism.L2.SG.Pf.LocCP.LocTied D → DensInputAt D) (hRIA : ∀ D : D7, RowsInputP D)
    (C₄ Cthr : ℝ) (h4 : 1 ≤ C₄) :
    ∃ CA C : ℝ, Cthr ≤ CA ∧ 1 ≤ CA ∧ 0 ≤ C ∧ C ≤ CA ∧
    ∀ (C0 CG CDel cT Cb : ℝ), 1 ≤ C0 → 0 ≤ CG → 4 < CDel → 0 < cT → 0 < Cb → 1 < cT * Cb →
    ∃ k0 : ℕ, ∀ (D : D7) (L : SizeData₂ D) (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (Y : Full X)
      (hF : FinX Y) (u u' : D.what₂.Word)
      (G0 : Sz.Glob (InfinitePlace D.host.E)) (de de' : ℕ → ℝ) (l : ℕ)
      (i0 i0' : ∀ _ : InfinitePlace X.B.I.F, Fin D.R.k) (νq : X.B.I.Ginf → Measure X.B.I.Ginf)
      (X0 : Fin (2 * D.R.rS + 2) → Fin X.B.I.n → X.B.I.E) (ψ : AddChar (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF X.B.I.F) ℂ)
      (Lsp : LocSp D Y.M) (ϖ : ∀ p : Formalism.MainNotions.S.LocalSplitGroups.PlF D, 𝒪[(D.s.atP p).Fp])
      (κ : Formalism.L2.SG.TermDef.Term D u u' (X.Fu u) (Y.what₂ u) → ℕ)
      (Q : Formalism.L2.SG.PairVal.PairSys D u u' (X.Fu u) (Y.what₂ u)) (nc Th Cp Cf c5 Cn : ℝ),
      u ≠ u' → Nonempty (SIso D.s (sOf hF)) → 0 ≤ L.sc.b →

      CarrierFull X hb Y u u' X0 ψ (supDens Lsp Y.δ ϖ u u' (X.Fu u) (Y.what₂ u) / ∏' p, alpD u u' p) C Th
        (Formalism.L2.SG.PairVal.vRdef D u u' (X.Fu u) (Y.what₂ u) Y.δ Y.M) Q i0 i0' νq C₄ CA G0 de de' l →
      Fintype.card (InfinitePlace X.B.I.F) = D.R.f →

      k0 ≤ G0.k →
      J.SzHyp G0 CA C0 CG CDel cT Cb L.sc.b Cp Th de de' (D.mem u).A.T (D.mem u').A.T (D.duS u) (D.duS u') l →
      16 ≤ Sz.cExp CDel cT Cb * Cf → Cf * Real.log L.sc.b ≤ G0.f * Real.log G0.k →
      2 * D.R.rS + 2 + D.R.f + 5 ≤ D.R.k →

      (D.mem u).A.T ≡ (D.mem u').A.T [MOD (Formalism.MainNotions.S.Lat.gS D) ^ 2] →
      Formalism.MainNotions.S.Lat.PrimeHyp D u (Formalism.MainNotions.S.Lat.Tu D u') → Formalism.L2.SG.Pf.LocCP.LocTied D →
      (∀ p, Irreducible (ϖ p)) → Formula Y.δ Lsp u u' (X.Fu u) (Y.what₂ u) nc → RowLabel κ →
      RowsSum (Formalism.L2.SG.PairVal.vRdef D u u' (X.Fu u) (Y.what₂ u) Y.δ Y.M) κ (nc * ∏' p, alpD u u' p)
        (Formalism.L2.SG.RealObj.VtPt X u u' 1 i0 i0' (Y.FN u) (Y.FN u') νq) →

      Formalism.L2.SG.MassDataForm.RowFormC X hb Y u u' X0 ψ (supDens Lsp Y.δ ϖ u u' (X.Fu u) (Y.what₂ u) / ∏' p, alpD u u' p) C Th
        (Formalism.L2.SG.PairVal.vRdef D u u' (X.Fu u) (Y.what₂ u) Y.δ Y.M) Q Y.M Y.δ i0 i0' νq κ nc →
      PB.MassDataHyp (massDataY X hb Y u u' X0 ψ (supDens Lsp Y.δ ϖ u u' (X.Fu u) (Y.what₂ u) / ∏' p, alpD u u' p) C Th
          (Formalism.L2.SG.PairVal.vRdef D u u' (X.Fu u) (Y.what₂ u) Y.δ Y.M) Q i0 i0' νq) →
      PB.Link (Y.tO u u') (massDataY X hb Y u u' X0 ψ (supDens Lsp Y.δ ϖ u u' (X.Fu u) (Y.what₂ u) / ∏' p, alpD u u' p) C Th
          (Formalism.L2.SG.PairVal.vRdef D u u' (X.Fu u) (Y.what₂ u) Y.δ Y.M) Q i0 i0' νq)
        G0 de (D.mem u).A.T (D.duS u) (D.duS u') →
      PB.SplitInputs (Y.tO u u') (massDataY X hb Y u u' X0 ψ (supDens Lsp Y.δ ϖ u u' (X.Fu u) (Y.what₂ u) / ∏' p, alpD u u' p) C Th
          (Formalism.L2.SG.PairVal.vRdef D u u' (X.Fu u) (Y.what₂ u) Y.δ Y.M) Q i0 i0' νq).tt →

      PB.SizeNumbers G0.k G0.r G0.f L.sc.b G0.g1 G0.g2 c5 Cn →
      (Y.tO u u').RowBig (Real.exp (-(c5 * G0.k * G0.f * Real.log G0.k)))
        ((D.duS u : ℝ) * (D.duS u') / (G0.size de (D.mem u).A.T (D.duS u)).Dstar) →
      (Y.tO u u').RowNotScalar (Real.exp (-(c5 * G0.k * G0.f * Real.log G0.k)))
        ((D.duS u : ℝ) * (D.duS u') / (G0.size de (D.mem u).A.T (D.duS u)).Dstar) →
      (Y.tO u u').RowNG (((2 : ℝ) ^ (G0.k - 2 * G0.r - 5))⁻¹ *
          Real.exp (Cn * ((2 * G0.r + 2 : ℕ) : ℝ) ^ 5 * G0.f * Real.log L.sc.b))
        ((D.duS u : ℝ) * (D.duS u') / (G0.size de (D.mem u).A.T (D.duS u)).Dstar) →
      (G0.size de (D.mem u).A.T (D.duS u)).Dstar = D.what₂.Dstar →

      Formalism.L2.SG.TermOp.KExpansion (X.Fu u) (X.Fu u') (Y.cs u) (Y.cs u') (Y.FN u) (Y.FN u') Y.hK (Y.Dt u) (Y.Dt u') →
      Formalism.L2.SG.TermOp.AbsConvT (X.Fu u) (X.Fu u') Y.TR (Y.cs u) (Y.cs u') (Y.FN u) (Y.FN u') →
      (Y.tO u u').IdDegenerate → (Y.tO u u').part (Y.tO u u').degSet = 0 →
      ‖(Y.tO u u').K0‖ ^ 2 ≤ (1 + (L.sc.b ^ 6)⁻¹) * ((D.duS u : ℝ) * (D.duS u') / D.what₂.Dstar) ∧
      L.hsSq u u' ≤ (1 + L.sc.b ^ (-(6 : ℝ))) * (D.duS u : ℝ) * (D.duS u' : ℝ) / D.what₂.Dstar := by sorry
