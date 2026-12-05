-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w7
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:37:22.997558+00:00
-- url     : https://prove2.me/submissions/56ff7712-5a37-4bb9-b2e8-654ba57230dc

import Theorems.hex_d9.hex_b3.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w18
import Theorems.hex_bd.hex_22.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w19
import Theorems.hex_9f.hex_58.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w20
import Theorems.hex_62.hex_3a.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w21
import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_7a.hex_60.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w7
namespace PinwheelDensity.ExactRange.Cover

private def selectChild (right : Bool) : BT → BT
  | .leaf w b => .leaf w b
  | .node l r => if right then r else l

private theorem child_valid (right : Bool) {t : BT} (h : btOK t = true) :
    btOK (selectChild right t) = true := by
  cases t with
  | leaf w b => exact h
  | node l r =>
    change (btOK l && btOK r) = true at h
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    cases right with
    | false => exact hl
    | true => exact hr

private abbrev CertifiedTree := {t : BT // btOK t = true}

private def certificateChild (right : Bool) (tree : CertifiedTree) : CertifiedTree :=
  ⟨selectChild right tree.1, child_valid right tree.2⟩

private def certificatePair (l r : CertifiedTree) : CertifiedTree :=
  ⟨nd l.1 r.1, Bool.and_eq_true_iff.mpr ⟨l.2, r.2⟩⟩

set_option maxRecDepth 8000 in
theorem _root_.solution :
    btOK certM5D9p5W7 = true := by
  let tree0 : CertifiedTree := ⟨certM5D9p5bW18, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w18⟩
  let tree1 : CertifiedTree := certificateChild true tree0
  let tree2 : CertifiedTree := certificateChild true tree1
  let tree3 : CertifiedTree := certificateChild true tree2
  let tree4 : CertifiedTree := certificateChild true tree3
  let tree5 : CertifiedTree := certificateChild true tree4
  let tree6 : CertifiedTree := ⟨certM5D9p5bW19, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w19⟩
  let tree7 : CertifiedTree := certificateChild false tree6
  let tree8 : CertifiedTree := certificateChild false tree7
  let tree9 : CertifiedTree := certificateChild false tree8
  let tree10 : CertifiedTree := certificateChild false tree9
  let tree11 : CertifiedTree := certificateChild true tree9
  let tree12 : CertifiedTree := certificateChild false tree11
  let tree13 : CertifiedTree := certificatePair tree10 tree12
  let tree14 : CertifiedTree := certificatePair tree5 tree13
  let tree15 : CertifiedTree := certificateChild true tree11
  let tree16 : CertifiedTree := certificateChild true tree8
  let tree17 : CertifiedTree := certificateChild false tree16
  let tree18 : CertifiedTree := certificatePair tree15 tree17
  let tree19 : CertifiedTree := certificatePair tree14 tree18
  let tree20 : CertifiedTree := certificateChild true tree16
  let tree21 : CertifiedTree := certificateChild false tree20
  let tree22 : CertifiedTree := certificateChild true tree20
  let tree23 : CertifiedTree := certificateChild true tree7
  let tree24 : CertifiedTree := certificateChild false tree23
  let tree25 : CertifiedTree := certificateChild false tree24
  let tree26 : CertifiedTree := certificatePair tree22 tree25
  let tree27 : CertifiedTree := certificatePair tree21 tree26
  let tree28 : CertifiedTree := certificateChild true tree24
  let tree29 : CertifiedTree := certificateChild false tree28
  let tree30 : CertifiedTree := certificateChild true tree28
  let tree31 : CertifiedTree := certificateChild true tree23
  let tree32 : CertifiedTree := certificateChild false tree31
  let tree33 : CertifiedTree := certificateChild false tree32
  let tree34 : CertifiedTree := certificatePair tree30 tree33
  let tree35 : CertifiedTree := certificatePair tree29 tree34
  let tree36 : CertifiedTree := certificatePair tree27 tree35
  let tree37 : CertifiedTree := certificatePair tree19 tree36
  let tree38 : CertifiedTree := certificateChild true tree32
  let tree39 : CertifiedTree := certificateChild true tree31
  let tree40 : CertifiedTree := certificatePair tree38 tree39
  let tree41 : CertifiedTree := certificateChild true tree6
  let tree42 : CertifiedTree := certificateChild false tree41
  let tree43 : CertifiedTree := certificateChild false tree42
  let tree44 : CertifiedTree := certificatePair tree40 tree43
  let tree45 : CertifiedTree := certificateChild true tree42
  let tree46 : CertifiedTree := certificateChild false tree45
  let tree47 : CertifiedTree := certificateChild false tree46
  let tree48 : CertifiedTree := certificateChild true tree46
  let tree49 : CertifiedTree := certificateChild true tree45
  let tree50 : CertifiedTree := certificateChild false tree49
  let tree51 : CertifiedTree := certificatePair tree48 tree50
  let tree52 : CertifiedTree := certificatePair tree47 tree51
  let tree53 : CertifiedTree := certificateChild true tree49
  let tree54 : CertifiedTree := certificateChild true tree41
  let tree55 : CertifiedTree := certificateChild false tree54
  let tree56 : CertifiedTree := certificateChild false tree55
  let tree57 : CertifiedTree := certificateChild true tree55
  let tree58 : CertifiedTree := certificateChild false tree57
  let tree59 : CertifiedTree := certificatePair tree56 tree58
  let tree60 : CertifiedTree := certificatePair tree53 tree59
  let tree61 : CertifiedTree := certificatePair tree52 tree60
  let tree62 : CertifiedTree := certificatePair tree44 tree61
  let tree63 : CertifiedTree := certificatePair tree37 tree62
  let tree64 : CertifiedTree := certificateChild true tree57
  let tree65 : CertifiedTree := certificateChild true tree54
  let tree66 : CertifiedTree := certificateChild false tree65
  let tree67 : CertifiedTree := certificatePair tree64 tree66
  let tree68 : CertifiedTree := certificateChild true tree65
  let tree69 : CertifiedTree := certificateChild false tree68
  let tree70 : CertifiedTree := certificateChild true tree68
  let tree71 : CertifiedTree := ⟨certM5D9p5bW20, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w20⟩
  let tree72 : CertifiedTree := certificateChild false tree71
  let tree73 : CertifiedTree := certificateChild false tree72
  let tree74 : CertifiedTree := certificateChild false tree73
  let tree75 : CertifiedTree := certificatePair tree70 tree74
  let tree76 : CertifiedTree := certificatePair tree69 tree75
  let tree77 : CertifiedTree := certificatePair tree67 tree76
  let tree78 : CertifiedTree := certificateChild true tree73
  let tree79 : CertifiedTree := certificateChild false tree78
  let tree80 : CertifiedTree := certificateChild true tree78
  let tree81 : CertifiedTree := certificateChild true tree72
  let tree82 : CertifiedTree := certificateChild false tree81
  let tree83 : CertifiedTree := certificatePair tree80 tree82
  let tree84 : CertifiedTree := certificatePair tree79 tree83
  let tree85 : CertifiedTree := certificateChild true tree81
  let tree86 : CertifiedTree := certificateChild false tree85
  let tree87 : CertifiedTree := certificateChild true tree85
  let tree88 : CertifiedTree := certificateChild true tree71
  let tree89 : CertifiedTree := certificateChild false tree88
  let tree90 : CertifiedTree := certificateChild false tree89
  let tree91 : CertifiedTree := certificatePair tree87 tree90
  let tree92 : CertifiedTree := certificatePair tree86 tree91
  let tree93 : CertifiedTree := certificatePair tree84 tree92
  let tree94 : CertifiedTree := certificatePair tree77 tree93
  let tree95 : CertifiedTree := certificateChild true tree89
  let tree96 : CertifiedTree := certificateChild false tree95
  let tree97 : CertifiedTree := certificateChild true tree95
  let tree98 : CertifiedTree := certificateChild true tree88
  let tree99 : CertifiedTree := certificateChild false tree98
  let tree100 : CertifiedTree := certificateChild false tree99
  let tree101 : CertifiedTree := certificatePair tree97 tree100
  let tree102 : CertifiedTree := certificatePair tree96 tree101
  let tree103 : CertifiedTree := certificateChild true tree99
  let tree104 : CertifiedTree := certificateChild true tree98
  let tree105 : CertifiedTree := certificatePair tree103 tree104
  let tree106 : CertifiedTree := certificatePair tree102 tree105
  let tree107 : CertifiedTree := ⟨certM5D9p5bW21, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w21⟩
  let tree108 : CertifiedTree := certificateChild false tree107
  let tree109 : CertifiedTree := certificatePair tree106 tree108
  let tree110 : CertifiedTree := certificatePair tree94 tree109
  let tree111 : CertifiedTree := certificatePair tree63 tree110
  have htree : certM5D9p5W7 = tree111.1 := by rfl
  exact Eq.mpr (congrArg (fun t : BT => btOK t = true) htree) tree111.2

end PinwheelDensity.ExactRange.Cover
