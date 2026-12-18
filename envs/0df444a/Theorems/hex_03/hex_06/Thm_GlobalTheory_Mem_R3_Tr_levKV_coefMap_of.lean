-- Prove2me | Theorems.hex_03.hex_06.Thm_GlobalTheory_Mem_R3_Tr_levKV_coefMap_of
-- name    : GlobalTheory.Mem.R3.Tr.levKV_coefMap_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T08:56:01.851472+00:00
-- url     : https://prove2.me/theorems/0306d50e-d5bd-52e8-adcd-b44685e2adb8
-- title:
--   Tr: lev KV coef Map of
-- statement:
--   The Tr construction uses the lev KV coef Map of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ReferenceTupleLiftFormsPassToCoeffEnlargement.lean#L128-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ReferenceTupleLiftFormsPassToCoeffEnlargement.lean#L128-L141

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
import Definitions.hex_9f.hex_0e.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HeckeFieldSplit
import Definitions.hex_e3.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_Imports
import Definitions.hex_a8.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReferenceTupleLiftFormsPassToCoeffEnlargement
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
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Tr

theorem GlobalTheory.Mem.R3.Tr.levKV_coefMap_of {E K L : Type} [Field E] [NumberField E] [Field K] [Field L] (ι : K →+* L) {m : ℕ}
    (w : HeightOneSpectrum (𝓞 E)) (χ₁ : Fin m → (𝓞 E ⧸ w.asIdeal)ˣ →* Kˣ) (χ₂ : Fin m → (𝓞 E ⧸ w.asIdeal)ˣ →* Lˣ)
    (h : ∀ s c, ((χ₂ s c : Lˣ) : L) = ι ((χ₁ s c : Kˣ) : K)) (nV r t s : ℕ) :
    (⟨Formalism.L2.Col.HKV (𝓞 E ⧸ w.asIdeal) nV r t, Formalism.L2.Col.lamKV (Formalism.L2.Col.extChi χ₂ s) nV r t⟩ :
        Formalism.L2.Col.Lev (𝓞 E ⧸ w.asIdeal) L nV) =
      Formalism.L2.Col.Lev.coefMap ι ⟨Formalism.L2.Col.HKV (𝓞 E ⧸ w.asIdeal) nV r t, Formalism.L2.Col.lamKV (Formalism.L2.Col.extChi χ₁ s) nV r t⟩ := by sorry
