-- Prove2me | Theorems.hex_2a.hex_a6.Thm_GlobalTheory_Mem_R3_Rw_Ties_crd_eq
-- name    : GlobalTheory.Mem.R3.Rw.Ties.crd_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T09:04:15.176486+00:00
-- url     : https://prove2.me/theorems/2aa6bb06-d584-52b6-a06d-ce7b09693b15
-- title:
--   Ties: crd eq
-- statement:
--   The Ties construction uses the crd eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ProvisionalRowsFurtherCompatibilitiesAtState.lean#L80-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ProvisionalRowsFurtherCompatibilitiesAtState.lean#L80-L90

import Mathlib
import Definitions.hex_6b.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowsAre
import Definitions.hex_7b.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalizationFreeStageTrueGroupColumnChoiceStep
import Definitions.hex_88.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsBIffCoreB
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_b7.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProvisionalRowsFurtherCompatibilitiesAtState
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr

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
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Rw.Ties
variable {B : Base} {f : Fr B.toPre} {T : TwDat B} {w : ColW B f T}
set_option maxHeartbeats 2000000

theorem GlobalTheory.Mem.R3.Rw.Ties.crd_eq (Z : w.Lt) (hX : B.fields.Ok) {Xg Xg' : Finset (Gc B w.px → B.LL)} {tr tr' : TrI B w.px} (h1 : Xg' = Xg)
    (h2 : tr' = tr) (a : w.I.ι) (M : Hs) (e : Df.MtCx w.I a ≃ₗ[ℂ] M.T)
    (j : (Fin (mAU (w.st Z) w.I hX Xg tr true a).n → (w.st Z).toD7.what₂.LL) →ₛₗ[(w.st Z).toD7.what₂.embLL] M.T)
    (j' : (Fin (mAU (w.st Z) w.I hX Xg' tr' true a).n → (w.st Z).toD7.what₂.LL) →ₛₗ[(w.st Z).toD7.what₂.embLL] M.T) (hj : HEq j' j)
    (h : ∀ y, IsCrd w.I hX a e
      (rowForm (D := (w.st Z).toD7) (famR (w.st Z) w.I hX Set.univ Xg tr).A (lev1 w.I) (chr1 w.I) (tAll w.I a) y) (j y)) (y) :
    IsCrd w.I hX a e
      (rowForm (D := (w.st Z).toD7) (famR (w.st Z) w.I hX Set.univ Xg' tr').A (lev1 w.I) (chr1 w.I) (tAll w.I a) y) (j' y) := by sorry
