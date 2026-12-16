-- Prove2me | Theorems.hex_00.hex_02.Thm_GlobalTheory_RowReal_om_fock_top_of_mat
-- name    : GlobalTheory.RowReal.om_fock_top_of_mat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:06:35.884667+00:00
-- url     : https://prove2.me/theorems/0002f298-34d5-5b25-8d24-e9d8f9a269a9
-- title:
--   Row Real: om fock top of mat
-- statement:
--   The Row Real construction uses the om fock top of mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdaptedFrameOrthonormal.lean#L159-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdaptedFrameOrthonormal.lean#L159-L192

import Mathlib
import Definitions.hex_38.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmFockCompact
import Definitions.hex_8c.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdaptedFrameOrthonormal
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_d4.hex_fd.Thm_Formalism_FourierDecayAlt_P_WittOrthonormalBasis_onb
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_7f.hex_a4.Thm_GlobalTheory_HeckeParts_CentralRel_top
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_e6.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_c1
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.RowReal
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowReal
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}

theorem GlobalTheory.RowReal.om_fock_top_of_mat {μ0 : T} (hL : L.Is μ0) (W : G.Weil) {U : Set T} (S : GridChoice W U)
    (g : Gc D.what₂.Tau (rowSizes D)) (t : T) (j : Fin D.R.m)
    (u : UG D.what₂.Tau ((rowSizes D).nR j)) (v : UG D.what₂.Tau ((rowSizes D).nR (j + 1)))
    (c1 : ∀ τ, compAt W.θ τ (mt _ (ptTop W g j)) = W.onb (.top (j : ℕ)) τ *
      (u τ).1.submatrix (Fin.cast (rank_top G (j := j) j.2.le)) (Fin.cast (rank_top G (j := j) j.2.le)) *
      (W.onb (.top (j : ℕ)) τ)⁻¹)
    (c2 : ∀ τ, compAt W.θ τ (mt _ (ptTop W g ((j : ℕ) + 1))) = W.onb (.top ((j : ℕ) + 1)) τ *
      (v τ).1.submatrix (Fin.cast (rank_top G (j := (j : ℕ) + 1) j.2)) (Fin.cast (rank_top G (j := (j : ℕ) + 1) j.2)) *
      (W.onb (.top ((j : ℕ) + 1)) τ)⁻¹)
    (d : FinDatum G t (.top t j)) (hd : S.Z.HasVec d) (Q Q' : PolF D (G.V (.top (j + 1))).rank (G.V (.top j)).rank)
    (hQ : trCol G j Q' = rowScal (rowEntries D sc.cGap) j g • linSub (homMat _ _ (u, v)) (trCol G j Q)) :
    W.om (.top t j) (G.toPair (.top t j) (ptTop W g j) (ptTop W g (j + 1))) (W.fock (.top t j) (movedVec t S d) Q) =
      W.fock (.top t j) (movedVec t S d) Q' := by sorry
