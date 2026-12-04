-- Prove2me | Theorems.hex_36.hex_52.Thm_GlobalTheory_ChainTw_StepScal_top_key
-- name    : GlobalTheory.ChainTw.StepScal.top_key
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T18:16:45.654485+00:00
-- url     : https://prove2.me/theorems/3652cc7d-f7c7-5b1a-a453-871f7a60c130
-- title:
--   Step Scal: top key
-- statement:
--   The Step Scal construction uses the top key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ChainStepScalarsOfRealisation.lean#L324-L438
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ChainStepScalarsOfRealisation.lean#L324-L438

import Mathlib
import Definitions.hex_0e.hex_80.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_StepExactNS
import Definitions.hex_90.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianAdjointExistsUniqueOfPosDef
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_8b.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChainStepScalarsOfRealisation
import Theorems.hex_3d.hex_c4.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LabelSettingScalars_reached_succ
import Theorems.hex_64.hex_5b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LabelSettingScalars_reached_zero
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto GlobalTheory.ChainTw
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (SplitProj IsProjAt IsIdemOf LiftsChar rdA grpCo frCo gAt)
open GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection (Blocks parahoric datum)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.LiftRows (Given)
noncomputable section
open GlobalTheory.IndefiniteRowSideFullHecke.LabelSettingScalars (EigSys rowPart badPl IsLValue IsIP IsUp topStep IsUpTop reached reached_zero reached_succ StepScalar TopScalar ScalarsWith Scalars)
open GlobalTheory GlobalTheory.ChainTw
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
open GlobalTheory.ChainTw.StepScal
open GlobalTheory.ChainOnto
set_option maxHeartbeats 4000000

theorem GlobalTheory.ChainTw.StepScal.top_key (R : RealDat D A Ks) (hN : GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction.NodeGap D) (hSoft : SoftQ D) (hQ : QOfVal D)
    (hLP : LPos D) (hLF : LFull D) (hSL : StepLam D) (h : RangeX R) (hRC : RChain R h)
    (hRU : RUnif R h) (hRP : RowPar R) (hIP : IPDict R) (δ : ℝ) (hδ : 0 < δ)
    (hNXt : ∀ t, Function.Bijective (toCC R h t) ∧ ∀ ipD ip, IsMet (comR R t) (stX R t) ipD ip →
      ∀ x y : (R.HX t).H, ⟪x, y⟫_ℂ = (δ : ℂ) * ip (toCC R h t y) (toCC R h t x))
    (K : ℂ) (φ : PolF D D.sp.X'.rank (Yc D (D.R.m - 1)).rank) (v : (R.MY (D.R.m - 1)).Vec)
    (hKU : IsUnif R (D.R.m - 1) (fun t => stY R t (D.R.m - 1)) (fun t => stX R t) (fun t => stepX R h t) K
      (fun _ => φ) fun _ => v) :
    ∀ (ipD₀ : SmT (R.MY (D.R.m - 1)) →ₗ[ℂ] SmT (R.MY (D.R.m - 1)) →ₗ⋆[ℂ] ℂ)
    (ipD₀' : SmT R.MX →ₗ[ℂ] SmT R.MX →ₗ⋆[ℂ] ℂ),
    (∀ v v' : (R.MY (D.R.m - 1)).Vec, ipD₀ (PiTensorProduct.tprod ℂ v) (PiTensorProduct.tprod ℂ v') =
      ∏ τ, ⟪(v' τ : (R.MY (D.R.m - 1)).H τ), (v τ : (R.MY (D.R.m - 1)).H τ)⟫_ℂ) →
    (∀ v v' : R.MX.Vec, ipD₀' (PiTensorProduct.tprod ℂ v) (PiTensorProduct.tprod ℂ v') =
      ∏ τ, ⟪(v' τ : R.MX.H τ), (v τ : R.MX.H τ)⟫_ℂ) →
    ∀ (t : T) (c : EigSys D), rowPart R (badPl R t) c ≠ ⊥ → ∀ B, GlobalTheory.LFun.IsSysParamD D (badPl R t) D.R.r c B →
      (∃ w₀, w₀ ≠ 0 ∧ IsAdjVec (stepX R h t) ipD₀ ipD₀' φ (PiTensorProduct.tprod ℂ v) w₀) ∧
      ∀ w₀, IsAdjVec (stepX R h t) ipD₀ ipD₀' φ (PiTensorProduct.tprod ℂ v) w₀ →
        ∃ l, IsLValue R t B D.R.m l ∧ (∃ q : ℝ, 0 < q ∧ (q : ℂ) = K / ipD₀' w₀ w₀) ∧
          ∀ z : ℝ, (z : ℂ) = K / ipD₀' w₀ w₀ → TopScalar R t c (z / δ * l) := by sorry
