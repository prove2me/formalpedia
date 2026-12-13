-- Prove2me | Theorems.hex_42.hex_67.Thm_SymQStab_Half_Certificate_Check2_Reg4_4b
-- name    : SymQStab.Half.Certificate.Check2_Reg4_4b
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:11:06.527109+00:00
-- url     : https://prove2.me/theorems/4267e917-bb29-524f-823d-9b814a6232cf
-- title:
--   Soundness of the region 4b interval checker
-- statement:
--   Soundness of the region 4b interval checker. The conjunction records the soundness properties of this analytic stage that are used in the following steps of the half-order proof.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Check2/Reg4_4b.lean

import Definitions.hex_c5.hex_ab.Def_YuHalf_Profile_IsoHelpers
import Definitions.hex_6e.hex_59.Def_YuHalf_Kernel_Defs
import Definitions.hex_09.hex_49.Def_YuHalf_Cert_YTableP3
import Definitions.hex_19.hex_cb.Def_YuHalf_Cert_Ball96Sound
import Definitions.hex_77.hex_43.Def_YuHalf_Cert_JetSound
import Definitions.hex_a6.hex_d3.Def_YuHalf_Cert_Check0Eval
import Definitions.hex_b7.hex_fd.Def_YuHalf_Cert_Check1Eval
import Definitions.hex_12.hex_ae.Def_YuHalf_Cert_Check2Eval
import Definitions.hex_4b.hex_46.Def_YuHalf_Cert_Check3Eval
import Definitions.hex_a2.hex_0a.Def_YuHalf_Cert_Check4Eval
import Definitions.hex_96.hex_f7.Def_QStab_Stage2_Induction
import Definitions.hex_76.hex_c3.Def_QStab_Stage1_Hull
import Definitions.hex_be.hex_ab.Def_YuHalf_Interface_Kernel_Check0
import Definitions.hex_47.hex_f4.Def_YuHalf_Interface_Profile_IsoProfile
import Definitions.hex_46.hex_2d.Def_YuHalf_Interface_Profile_Check1
import Definitions.hex_98.hex_01.Def_YuHalf_Interface_Check2_Reg123_Ball
import Definitions.hex_8a.hex_58.Def_YuHalf_Interface_Check2_Regions123
import Definitions.hex_1d.hex_3d.Def_YuHalf_Interface_Check2_Reg4_Common
import Definitions.hex_3f.hex_e7.Def_YuHalf_Interface_Duality_CSReduction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval
open YuHalf.Kernel
open YuHalf.Check2

theorem SymQStab.Half.Certificate.Check2_Reg4_4b :
    (∀ (c : Bool) (x y : B) (k : Bool) (hx : x.ok = k) (hy : y.ok = k), (bsel c x y).ok = k) ∧
    (∀ {c : Prop} [Decidable c] {t : Bool}
    (h : (if c then t else false) = true), c ∧ t = true) ∧
    (∀ {b : BandSpec} (hb : b.Valid)
    {p0a p0b p1a p1b dlB dhB : B} {tag : Nat} {p0 p1 d : ℝ}
    (hd0 : 0 < d) (hp01 : p0 ≤ p1)
    (h4a_done : ∀ q0 q1 : ℝ,
      (let m := (q0 + q1) / 2
       let z := q1 - q0
       0 ≤ z ∧ (
         (3 / 1024 ≤ m ∧ m ≤ 1 / 32 ∧ z ≤ 1 / 512) ∨
         (1 / 32 ≤ m ∧ m ≤ 1 / 8 ∧ z ≤ 1 / 128) ∨
         (1 / 8 ≤ m ∧ m ≤ 7 / 8 ∧ z ≤ 1 / 16) ∨
         (7 / 8 ≤ m ∧ m ≤ 31 / 32 ∧ z ≤ 1 / 128) ∨
         (31 / 32 ≤ m ∧ m ≤ 1009 / 1024 ∧ z ≤ 1 / 512))) →
      TwoPtIneq b.alR b.muR b.lamR q0 q1 d)
    (hEx0 : ExactPt p0a ∧ ExactPt p0b)
    (hEx1 : ExactPt p1a ∧ ExactPt p1b)
    (hD : LeafDBounds dlB dhB d)
    (hEval : checkReg4bLeaf b.al.toB b.mu.toB b.lam.toB p0a p0b p1a p1b dlB dhB tag = true)
    (hBox : Box3 p0a p0b p1a p1b dlB dhB p0 p1 d), TwoPtIneq b.alR b.muR b.lamR p0 p1 d) := by sorry
