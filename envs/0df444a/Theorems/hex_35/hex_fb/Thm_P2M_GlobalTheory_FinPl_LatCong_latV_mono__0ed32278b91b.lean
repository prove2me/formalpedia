-- Prove2me | Theorems.hex_35.hex_fb.Thm_P2M_GlobalTheory_FinPl_LatCong_latV_mono__0ed32278b91b
-- name    : P2M_GlobalTheory_FinPl_LatCong_latV_mono__0ed32278b91b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T15:40:11.727376+00:00
-- url     : https://prove2.me/theorems/35fb9bc8-4cd5-5dbb-a46e-88c24e4f19df
-- title:
--   P2 M Global Theory Fin Pl Lat Cong lat V mono  0ed32278b91b: P2 M Global Theory Fin Pl Lat Cong lat V mono  0ed32278b91b
-- statement:
--   The P2 M Global Theory Fin Pl Lat Cong lat V mono  0ed32278b91b construction uses the P2 M Global Theory Fin Pl Lat Cong lat V mono  0ed32278b91b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HomLatticeAtPlacesCongrLocalLattices.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HomLatticeAtPlacesCongrLocalLattices.lean#L20-L24

import Mathlib
import Definitions.hex_f0.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ProdDat
import Definitions.hex_d1.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TensorOneApply
import Definitions.hex_18.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OneSubIdemQMulSelf
import Definitions.hex_2a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticesAgreeAlmostEverywhere
import Definitions.hex_4f.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HomLatticeAtPlacesCongrLocalLattices
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.LocMod GlobalTheory.SplitWeil ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.LatCong
open GlobalTheory.FinPl.SetCut
variable {D : D7}

theorem P2M_GlobalTheory_FinPl_LatCong_latV_mono__0ed32278b91b (V : HSp D) (L : Lat V) {P P' : Pl D → Prop} (h : ∀ w, P w → P' w) :
    latV V L P ≤ latV V L P' := by sorry

alias «GlobalTheory».«FinPl».«LatCong».«latV_mono'» := P2M_GlobalTheory_FinPl_LatCong_latV_mono__0ed32278b91b
