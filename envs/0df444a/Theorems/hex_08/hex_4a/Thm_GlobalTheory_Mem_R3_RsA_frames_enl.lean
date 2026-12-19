-- Prove2me | Theorems.hex_08.hex_4a.Thm_GlobalTheory_Mem_R3_RsA_frames_enl
-- name    : GlobalTheory.Mem.R3.RsA.frames_enl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T12:43:33.687505+00:00
-- url     : https://prove2.me/theorems/084a97df-b559-5c45-9ac1-7ed290140151
-- title:
--   Rs A: frames enl
-- statement:
--   The Rs A construction uses the frames enl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DefiniteFormsReadingResetBaseEnlargement.lean#L231-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DefiniteFormsReadingResetBaseEnlargement.lean#L231-L270

import Mathlib
import Definitions.hex_fd.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicReadingDefiniteFormsGivenCoefficientStatement
import Definitions.hex_f9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EnlargedBaseCoefficientSpacesIsometricMapsStatement
import Definitions.hex_76.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SeedAtReadingKeeping
import Definitions.hex_21.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ParabolicCharacterEqProdSuperdiagonalSum
import Definitions.hex_24.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEmbOfRangeLe
import Definitions.hex_a8.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReferenceTupleLiftFormsPassToCoeffEnlargement
import Definitions.hex_7d.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseWeightEqForcedLiftWeightStatement
import Definitions.hex_ee.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsBaseEnlargementFixedCoefFieldOfCoeffEnlargemen
import Definitions.hex_77.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_Forms
import Definitions.hex_5f.hex_86.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoefAEqOfHeq
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_88.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsBIffCoreB
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_22.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CrdOver
import Definitions.hex_bd.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RSideA
import Definitions.hex_c2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NVNeZero
import Definitions.hex_b1.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteFormsReadingResetBaseEnlargement
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_fa.hex_47.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Tr
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.RsA
open Formalism.IndefR.Mult Formalism.IndefR.Datum
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
set_option maxHeartbeats 2000000

theorem GlobalTheory.Mem.R3.RsA.frames_enl {B B' : Base} {f : Fr B.toPre} {f' : Fr B'.toPre} {T : TwDat B} {T' : TwDat B'} {w : ColW B f T} (w' : ColW B' f' T')
    {Z : w.Lt} (Z' : w'.Lt) {hX : B.fields.Ok} {Wt : Set B.places.Pl} (z : Dat (w.st Z) w.I hX T Wt)
    (hPre : B'.toPre = B.toPre) (hf : HEq f' f) (hp : HEq w'.px w.px) :
    ∃ (ΛY : ∀ j, Submodule (𝓞 (w'.st Z').toD7.host.E) (Fin (Yc (w'.st Z').toD7 j).rank → (w'.st Z').toD7.host.E))
      (ΛV : ∀ j, Submodule (𝓞 (w'.st Z').toD7.host.E) (Fin (Vc (w'.st Z').toD7 j).rank → (w'.st Z').toD7.host.E))
      (ΛW : ∀ j, Submodule (𝓞 (w'.st Z').toD7.host.E) (Fin (Wc (w'.st Z').toD7 j).rank → (w'.st Z').toD7.host.E))
      (βY : ∀ j, GL (Fin (Yc (w'.st Z').toD7 j).rank) (Datum.EAf (w'.st Z').toD7))
      (βW : ∀ j, GL (Fin (Wc (w'.st Z').toD7 j).rank) (Datum.EAf (w'.st Z').toD7)),
      (HEq ΛY z.R.ΛY ∧ HEq ΛV z.R.ΛV ∧ HEq ΛW z.R.ΛW ∧ HEq βY z.R.βY ∧ HEq βW z.R.βW) ∧
      (∀ j, j < (w'.st Z').toD7.R.m → IsSDFrame (Yc (w'.st Z').toD7 j) (βY j) (ΛY j) ((w'.st Z').toD7.host.g 0 * (w'.st Z').toD7.host.g 1)) ∧
      (∀ i, IsSDFrame (Vc (w'.st Z').toD7 i) 1 (ΛV i) 1) ∧ (∀ i, IsSDFrame (Wc (w'.st Z').toD7 i) (βW i) (ΛW i) 1) ∧
      (∀ Pg : Finset (Pl (w'.st Z').toD7.host.E), Pg = (B'.primes w'.px).vGs →
        (Seed.Frm.FramesExistDiagonal (w'.st Z').toD7 Pg → Seed.Frm.NormalFrameConditionsDiagonal Pg βY βW) ∧ HEq Pg z.R.Pg ∧ HEq Pg z.R.Sb ∧
        ∀ eG : Gc B' w'.px ≃* G0 Pg (w'.st Z').toD7.R.r, IsPlacewiseIdentity (w'.st Z') (px := w'.px) eG → HEq eG z.R.eG) ∧
      (∀ ψ, IsStdChar (w'.st Z').toD7 ψ (-1) → HEq ψ z.R.ψ) ∧ (∀ θ : InfFam (w'.st Z').toD7, IsInfFam θ → HEq θ z.R.θ) ∧
      ∀ βV : ∀ j, GL (Fin (Vc (w'.st Z').toD7 j).rank) (Datum.EAf (w'.st Z').toD7), (∀ j, βV j = 1) → HEq βV z.R.βV := by sorry
