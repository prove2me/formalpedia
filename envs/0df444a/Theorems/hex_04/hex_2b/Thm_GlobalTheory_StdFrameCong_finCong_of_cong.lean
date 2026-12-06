-- Prove2me | Theorems.hex_04.hex_2b.Thm_GlobalTheory_StdFrameCong_finCong_of_cong
-- name    : GlobalTheory.StdFrameCong.finCong_of_cong
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:20:13.347476+00:00
-- url     : https://prove2.me/theorems/042ba318-0e08-5f10-98f0-641d09cc1315
-- title:
--   Std Frame Cong: fin Cong of cong
-- statement:
--   The Std Frame Cong construction uses the fin Cong of cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCongruenceLevelMapsIntoLatticeCongruence.lean#L240-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCongruenceLevelMapsIntoLatticeCongruence.lean#L240-L264

import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_46.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCongruenceLevelMapsIntoLatticeCongruence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.StdFrameCong
open ReciprocityTheory.Aut

theorem GlobalTheory.StdFrameCong.finCong_of_cong {D : D7} {V : HSp D} {n : ℕ} {P : principalLevelFrame.RowPsi V n}
    {hF : D.host.F = maximalRealSubfield D.host.E} (hS : StdFrame hF P) (N : ℕ) (κ : Formalism.AUTREP.GAf D.host.E n)
    (hκ : Formalism.L2.NG.Cong D.host.E n (2 * N) κ) : GlobalTheory.Member.FinCong V N (P.ψ κ) := by sorry
