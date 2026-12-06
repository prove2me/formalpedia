-- Prove2me | Theorems.hex_13.hex_87.Thm_P2M_GlobalTheory_HypAdapt_exists_frame_hyp__990d3d46eaf9
-- name    : P2M_GlobalTheory_HypAdapt_exists_frame_hyp__990d3d46eaf9
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:21:00.139498+00:00
-- url     : https://prove2.me/theorems/13875032-d256-51ac-90d9-e5e5e1ff306d
-- title:
--   P2 M Global Theory Hyp Adapt exists frame hyp  990d3d46eaf9: P2 M Global Theory Hyp Adapt exists frame hyp  990d3d46eaf9
-- statement:
--   The P2 M Global Theory Hyp Adapt exists frame hyp  990d3d46eaf9 construction uses the P2 M Global Theory Hyp Adapt exists frame hyp  990d3d46eaf9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsAdaptedLatticeFrame.lean#L83-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsAdaptedLatticeFrame.lean#L83-L95

import Mathlib
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
import Definitions.hex_af.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinMaximalParabolic_ba70374362366937
import Definitions.hex_6c.hex_e8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinContinuationOfDoublingMethod_c7975a4d50dc59a4
import Definitions.hex_8d.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixSDblDecZero
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_d9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAdaptedLatticeFrame
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal Matrix TensorProduct Topology
open Filter NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.RegSW GlobalTheory.EisCont GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine
open GlobalTheory.Core.Rk.SWLaw (dblDec zeroSp)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HypAdapt
open Formalism.UG (cT bc cT_mul cT_one)
open Matrix
variable {R : Type} [CommRing R] (s : R →+* R) {n r m : ℕ} (J : Matrix (Fin n) (Fin n) R)

theorem P2M_GlobalTheory_HypAdapt_exists_frame_hyp__990d3d46eaf9 (hn : m + 2 * r = n) {X Y : Matrix (Fin n) (Fin r) R} {I : Matrix (Fin n) (Fin m) R}
    {G c : Matrix (Fin m) (Fin m) R} (ε : Fin m → Bool) {t : R} (ht : t + t = 1) (hs : s t = t)
    (XX : cT s X * J * X = 0) (YY : cT s Y * J * Y = 0) (YX : cT s Y * J * X = 1) (XY : cT s X * J * Y = 1)
    (IX : cT s I * J * X = 0) (IY : cT s I * J * Y = 0) (XI : cT s X * J * I = 0) (YI : cT s Y * J * I = 0)
    (II : cT s I * J * I = G) (hc : cT s c * G * c = diagonal fun i => if ε i then 1 else -1) :
    ∃ (b : GL (Fin n) R) (δ : Fin n → Bool), (cT s b.1 * J * b.1 = diagonal fun i => if δ i then 1 else -1) ∧
      cT s (b⁻¹).1 * (b⁻¹).1 * X = (J * Y : Matrix (Fin n) (Fin r) R) * diagonal fun _ : Fin r => t := by sorry

alias «GlobalTheory».«HypAdapt».«exists_frame_hyp'» := P2M_GlobalTheory_HypAdapt_exists_frame_hyp__990d3d46eaf9
