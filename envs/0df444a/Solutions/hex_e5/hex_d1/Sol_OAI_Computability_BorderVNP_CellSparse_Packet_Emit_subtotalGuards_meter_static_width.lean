-- Prove2me | solution 1 for OAI.Computability.BorderVNP.CellSparse.Packet.Emit.subtotalGuards_meter_static_width
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-08T20:12:02.046059+00:00
-- url     : https://prove2.me/submissions/b939aaa8-97b1-4f24-b057-bbee19bf037f

import Mathlib
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_0a.hex_62.Def_BorderMachine433D02
import Definitions.hex_c6.hex_46.Def_BorderMachine433D04
import Definitions.hex_a9.hex_2e.Def_BorderSite433
import Theorems.hex_8a.hex_47.Thm_OAI_Computability_BorderVNP_CellSparse_Packet_Emit_Local_sweepPrinter_meter_static_width
import Theorems.hex_b8.hex_6f.Thm_OAI_Computability_BorderVNP_CellSparse_Packet_Emit_measured_blockMultiplicity
import Theorems.hex_44.hex_ea.Thm_OAI_Computability_BorderVNP_CellSparse_Packet_Emit_measured_getBlocks
import Theorems.hex_87.hex_eb.Thm_OAI_Computability_BorderVNP_CellSparse_Packet_Emit_measured_sumBinary
import Theorems.hex_89.hex_9c.Thm_OAI_Computability_BorderVNP_CellSparse_Packet_Emit_program_output_width
import Theorems.hex_4e.hex_56.Thm_OAI_Computability_BorderVNP_StackProcedure_listFlatten_degree
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
-- Reduced names in polynomial degree certificates.
open OAI.Computability.BorderVNP.StackProcedure.DegreeCertificate renaming add → dc0
open OAI.Computability.BorderVNP.StackProcedure.DegreeCertificate renaming c → dc1
open OAI.Computability.BorderVNP.StackProcedure.DegreeCertificate renaming comp → dc2
open OAI.Computability.BorderVNP.StackProcedure.DegreeCertificate renaming mul → dc3
open OAI.Computability.BorderVNP.StackProcedure.DegreeCertificate renaming x → dc5
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming boolCode → dc7
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming bound → dc8
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming comp → dc12
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming swap → dc32
open OAI.ExactQuantumFactoring.BitStackProgram renaming emptyCode → dc34
open OAI.ExactQuantumFactoring.BitStackProgram renaming prodCode → dc38
set_option autoImplicit false

namespace OAI.Computability.VPVNP.MotifGrid
end OAI.Computability.VPVNP.MotifGrid
namespace OAI.Computability.BorderVNP.CellSparse
end OAI.Computability.BorderVNP.CellSparse
namespace OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
end OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
namespace OAI.Computability.BorderVNP.TeamTapeHandoff
end OAI.Computability.BorderVNP.TeamTapeHandoff
namespace OAI.Computability.BorderVNP.Shortening.StaticRows
end OAI.Computability.BorderVNP.Shortening.StaticRows
namespace OAI.Computability.BorderVNP.TeamTapeInputRoute
end OAI.Computability.BorderVNP.TeamTapeInputRoute
namespace OAI.Computability.BorderVNP.TeamLocalClock
end OAI.Computability.BorderVNP.TeamLocalClock
namespace OAI.Computability.BorderVNP.TeamPrivateFragment
end OAI.Computability.BorderVNP.TeamPrivateFragment
namespace OAI.Computability.BorderVNP.TeamRecords
end OAI.Computability.BorderVNP.TeamRecords
namespace OAI.Computability.VPVNP.LiveProgram
end OAI.Computability.VPVNP.LiveProgram
namespace OAI.Computability.BorderVNP.Packing.Directory
end OAI.Computability.BorderVNP.Packing.Directory
namespace OAI.Computability.BorderVNP.GeometryFrameEncoding
end OAI.Computability.BorderVNP.GeometryFrameEncoding
namespace OAI.Computability.BorderVNP.GridPlacement
end OAI.Computability.BorderVNP.GridPlacement
namespace OAI.Computability.BorderVNP.Crossing.Profile.Cell
end OAI.Computability.BorderVNP.Crossing.Profile.Cell
namespace OAI.Computability.BorderVNP.CellSparse.Packet.Source
end OAI.Computability.BorderVNP.CellSparse.Packet.Source
namespace OAI.Computability.BorderVNP.Crossing.CellBox
end OAI.Computability.BorderVNP.Crossing.CellBox
namespace OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
end OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
-- OAI.Computability.BorderVNP.CellEmitWordCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram
open RationalHitting.StackLanguage (codeWord)

variable {α : Type} {ea : α → List Bool} {a b : α → List Bool}

/-- The framing table uses seven source steps per payload bit and fixed overhead. -/
theorem meter_codeWordP (xs : List Bool) : codeWordP.meter xs ≤ 10*xs.length+7 := by
  have h := codeWordP.cost_le_bound xs
  change _ ≤ (Polynomial.C 7*Polynomial.X+Polynomial.C 5).eval xs.length at h
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] at h
  simp only [Procedure.meter,id_eq,RationalHitting.StackLanguage.codeWord_length]
  omega

/-- The physical concatenation program has linear overhead in both of its child
executions and the words copied through its registers. -/
theorem meter_wordAppend (p : Word ea a) (q : Word ea b) (x : α) :
    (wordAppend p q).meter x ≤ 10^12*(p.meter x+q.meter x) := by
  have h := Procedure.meter_comp Procedure.append (p.pair q) x
  have hp := Procedure.meter_pair p q x
  have ha := Procedure.meter_append (a x,b x)
  have hw := p.words_le_meter x
  have hz := q.words_le_meter x
  simp only [id_eq] at hw hz
  simp only [prodCode,pairBits_length,id_eq] at ha
  unfold wordAppend
  omega

/-- Prepending a fixed prefix charges its actual length in addition to the
child's clean execution. -/
theorem meter_wordPrepend (tag : List Bool) (p : Word ea a) (x : α) :
    (wordPrepend tag p).meter x ≤ 32*(p.meter x+tag.length+1) := by
  let q := Procedure.prepend id tag
  have h := Procedure.meter_comp q p x
  have hp := q.cost_le_bound (a x)
  change q.cost (a x) ≤ (Polynomial.C (tag.length+1)).eval _ at hp
  rw [Polynomial.eval_C] at hp
  have hw := p.words_le_meter x
  simp only [id_eq] at hw
  have hq : q.meter (a x) ≤ 2*((a x).length+tag.length+1) := by
    simp only [Procedure.meter,id_eq,List.length_append]
    omega
  simpa only [wordPrepend,Procedure.meter_result] using (h.trans (by omega))

/-- A constant emitter clears its actual input and prints the fixed result. -/
theorem meter_constWord (ea : α → List Bool) (w : List Bool) (x : α) :
    (constWord (ea:=ea) w).meter x ≤ 3*((ea x).length+w.length+1) :=
  Procedure.meter_constant ea id w x

/-- Framing a computed payload is linear in its own measured execution. -/
theorem meter_framed (p : Word ea a) (x : α) : (framed p).meter x ≤ 120*p.meter x := by
  have h := Procedure.meter_comp codeWordP p x
  have hq := meter_codeWordP (a x)
  have hw := p.words_le_meter x
  simp only [id_eq] at hw
  exact h.trans (by omega)

/-- One complete native instruction record uses a marker and one framed payload. -/
theorem meter_singleRecord (p : Word ea a) (x : α) : (singleRecord p).meter x ≤ 4000*p.meter x := by
  have h := meter_wordPrepend [true] (framed p) x
  have hf := meter_framed p x
  have hw := p.words_le_meter x
  simp only [List.length_singleton] at h
  simpa only [singleRecord,Procedure.meter_congrFun] using h.trans (by omega)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellCQFListFlattenCost
section

set_option maxHeartbeats 6000000
namespace OAI
namespace Computability
namespace BorderVNP
set_option maxRecDepth 40000
namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

/-- The installed word join has a quadratic clock in its list-coded input. -/
theorem listJoinWords_degree_cellBudget : listJoinWords.bound.natDegree ≤ 2 := by set_option maxRecDepth 40000 in set_option maxHeartbeats 6000000 in exact ((@(let za := (@_root_.Polynomial.{0} Nat (@_root_.Nat.instSemiring)); let zb := (@_root_.HAdd.hAdd.{0, 0, 0} (@za) (@za) (@za) (@_root_.instHAdd.{0} (@za) (@_root_.Polynomial.instAdd.{0} Nat (@_root_.Nat.instSemiring)))); let zc := (@_root_.List.{0} Bool); let zd := (@_root_.List.{0} (@zc)); let ze := (@dc8 (@zd)); let zf := (@_root_.Prod.{0, 0} (@zd)); let zg := (@zf (@zc)); let zh := (@_root_.id.{1} (@zc)); let zi := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.listCode (@zc) (@zh)); let zj := (@dc38 (@zd)); let zk := (@zj (@zc) (@zi) (@zh)); let zl := (@_root_.Prod.mk.{0, 0} (@zd)); let zm := (@zl (@zc)); let zn := (@_root_.id.{1} (@zd)); let zo := (@_root_.List.nil.{0} Bool); let zp := (@(fun (_pt_v2 : (@zd)) => (@zo))); let zq := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.identity (@zd) (@zi)); let zr := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.constant (@zd) (@zc) (@zi) (@zh) (@zo)); let zs := (@ze (@zg) (@zi) (@zk) ((@(fun («a» : (@zd)) => (@zm (@zn (@«a»)) (@zo)))) :) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.pair (@zd) (@zd) (@zc) (@zi) (@zi) (@zh) (@zn) ((@zp) :) (@zq) (@zr))); let zt := (@_root_.HMul.hMul.{0, 0, 0} (@za) (@za) (@za) (@_root_.instHMul.{0} (@za) (@_root_.Polynomial.instMul.{0} Nat (@_root_.Nat.instSemiring)))); let zu := (@_root_.Semiring.toNonAssocSemiring.{0} Nat (@_root_.Nat.instSemiring)); let zv := (@_root_.Semiring.toNonAssocSemiring.{0} (@za) (@_root_.Polynomial.semiring.{0} Nat (@_root_.Nat.instSemiring))); let zw := (@_root_.DFunLike.coe.{1, 1, 1} (@_root_.RingHom.{0, 0} Nat (@za) (@zu) (@zv)) Nat ((@(fun (_pt_v3 : Nat) => (@za))) :) (@_root_.RingHom.instFunLike.{0, 0} Nat (@za) (@zu) (@zv)) (@_root_.Polynomial.C.{0} Nat (@_root_.Nat.instSemiring))); let zx := (@_root_.OfNat.ofNat.{0} Nat); let zy := (@zx (nat_lit 4) (@_root_.instOfNatNat (nat_lit 4))); let zz := (@zw (@zy)); let zA := (@zt (@zz)); let zB := (@_root_.Polynomial.X.{0} Nat (@_root_.Nat.instSemiring)); let zC := (@zb (@zB)); let zD := (@zC (@zs)); let zE := (@zA (@zD)); let zF := (@zx (nat_lit 2) (@_root_.instOfNatNat (nat_lit 2))); let zG := (@zw (@zF)); let zH := (@zb (@zE) (@zG)); let zI := (@_root_.Polynomial.comp.{0} Nat (@_root_.Nat.instSemiring)); let zJ := (@dc8 (@zg)); let zK := (@zJ (@zc) (@zk) (@zh)); let zL := (@_root_.Prod.{0, 0} (@zc)); let zM := (@zL (@zc)); let zN := (@_root_.Prod.fst.{0, 0} (@zc)); let zO := (@_root_.Prod.snd.{0, 0} (@zc)); let zP := (@(fun (_pt_v7 : (@zM)) => (@_root_.HAppend.hAppend.{0, 0, 0} (@zc) (@zc) (@zc) (@_root_.instHAppendOfAppend.{0} (@zc) (@_root_.List.instAppend.{0} Bool)) (@zN (@zc) (@_pt_v7)) (@zO (@zc) (@_pt_v7))))); let zQ := (@_root_.Prod.swap.{0, 0} (@zc)); let zR := (@zQ (@zc)); let zS := (@_root_.Function.comp.{1, 1, 1} (@zM) (@zM) (@zc) ((@zP) :) (@zR)); let zT := (@_root_.Prod.mk.{0, 0} (@zc)); let zU := (@zT (@zc)); let zV := (@_root_.Prod.snd.{0, 0} (@zd)); let zW := (@zV (@zc)); let zX := (@_root_.Prod.fst.{0, 0} (@zd)); let zY := (@zX (@zc)); let zZ := (@dc38 (@zc)); let zba := (@zZ (@zc) (@zh) (@zh)); let zbb := (@dc32 (@zc)); let zbc := (@zbb (@zc) (@zh) (@zh)); let zbd := (@dc12 (@zM) (@zM) (@zc) (@zba) (@zba) (@zh) (@zR) ((@zP) :) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.append) (@zbc)); let zbe := (@zK ((@(fun («x» : (@zg)) => (@_root_.List.foldl.{0, 0} (@zc) (@zc) ((@(fun («b» : (@zc)) => (@(fun (_pt_v6 : (@zc)) => (@zS (@zU (@_pt_v6) (@«b»))))))) :) (@zW (@«x»)) (@zY (@«x»))))) :) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.foldList (@zc) (@zc) (@zh) (@zh) (@zS) (@zo) (@zbd) (@zB) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.listJoinWords._proof_2))); let zbf := (@zx (nat_lit 1) (@_root_.instOfNatNat (nat_lit 1))); let zbg := (@zf (@zd)); let zbh := (@zj (@zd) (@zi) (@zi)); let zbi := (@zl (@zd)); let zbj := (@ze (@zbg) (@zi) (@zbh) ((@(fun (_pt_v8 : (@zd)) => (@zbi (@_pt_v8) (@_pt_v8)))) :) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.duplicate (@zd) (@zi))); let zbk := (@zC (@zbj)); let zbl := (@zA (@zbk)); let zbm := (@zb (@zbl) (@zG)); let zbn := (@dc8 (@zbg)); let zbo := (@zX (@zd)); let zbp := (@zV (@zd)); let zbq := (@zbn (@zg) (@zbh) (@zk) ((@(fun (_pt_v9 : (@zbg)) => (@zm (@zn (@zbo (@_pt_v9))) (@zp (@zbp (@_pt_v9)))))) :) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.parallel (@zd) (@zd) (@zd) (@zi) (@zi) (@zi) (@zn) (@zc) (@zh) ((@zp) :) (@zq) (@zr))); let zbr := (@zx (nat_lit 14) (@_root_.instOfNatNat (nat_lit 14))); let zbs := (@zw (@zbr)); let zbt := (@zt (@zbs) (@zB)); let zbu := (@dc0 (@zbt)); let zbv := (@zx (nat_lit 8) (@_root_.instOfNatNat (nat_lit 8))); let zbw := (@zw (@zbv)); let zbx := (@zx (nat_lit 0) (@_root_.instOfNatNat (nat_lit 0))); let zby := (@dc3 (@zbs) (@zB) (@zbx) (@zbf) (@dc1 (@zbr)) (@dc5)); let zbz := (@dc1 (@zbv)); let zbA := (@zbu (@zbw) (@zbf) (@zbx) (@zby) (@zbz)); let zbB := (@dc3 (@zz)); let zbC := (@dc1 (@zy)); let zbD := (@dc0 (@zB)); let zbE := (@zbD (@zbj) (@zbf) (@zbf) (@dc5) (@zbA)); let zbF := (@dc1 (@zF)); let zbG := (@zL (@zd)); let zbH := (@zZ (@zd) (@zh) (@zi)); let zbI := (@zbn (@zbG) (@zbh) (@zbH)); let zbJ := (@_root_.Function.comp.{1, 1, 1} (@zbg) (@zbg)); let zbK := (@zT (@zd)); let zbL := (@(fun (_pt_v10 : (@zbg)) => (@zbK (@zp (@zbo (@_pt_v10))) (@zbp (@_pt_v10))))); let zbM := (@_root_.Prod.swap.{0, 0} (@zd)); let zbN := (@zbM (@zd)); let zbO := (@(fun (_pt_v11 : (@zbg)) => (@zbi (@zn (@zbo (@_pt_v11))) (@zbp (@_pt_v11))))); let zbP := (@zbJ (@zbg) (@zbN) ((@zbO) :)); let zbQ := (@dc12 (@zbg) (@zbg)); let zbR := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.left (@zd)); let zbS := (@zbR (@zc) (@zd) (@zi) (@zh) ((@zp) :) (@zr) (@zi)); let zbT := (@dc32 (@zd)); let zbU := (@zbT (@zd) (@zi) (@zi)); let zbV := (@zbR (@zd) (@zd) (@zi) (@zi) (@zn) (@zq) (@zi)); let zbW := (@zbQ (@zbg) (@zbh) (@zbh) (@zbh) ((@zbO) :) (@zbN) (@zbU) (@zbV)); let zbX := (@zbI (@zbJ (@zbG) ((@zbL) :) (@zbP)) (@zbQ (@zbG) (@zbh) (@zbh) (@zbH) (@zbP) ((@zbL) :) (@zbS) (@zbW))); let zbY := (@zC (@zbX)); let zbZ := (@zA (@zbY)); let zca := (@zb (@zbZ) (@zG)); let zcb := (@dc8 (@zbG)); let zcc := (@zcb (@zg) (@zbH) (@zk) (@zQ (@zd)) (@zbb (@zd) (@zh) (@zi))); let zcd := (@zI (@zcc)); let zce := (@zbn (@zbg) (@zbh) (@zbh)); let zcf := (@zce (@zbP) (@zbW)); let zcg := (@zC (@zcf)); let zch := (@zA (@zcg)); let zci := (@zb (@zch) (@zG)); let zcj := (@zbI ((@zbL) :) (@zbS)); let zck := (@zce ((@zbO) :) (@zbV)); let zcl := (@zC (@zck)); let zcm := (@zA (@zcl)); let zcn := (@zb (@zcm) (@zG)); let zco := (@zce (@zbN) (@zbU)); let zcp := (@zb (@zbt)); let zcq := (@zt (@zbw)); let zcr := (@ze (@zd) (@zi) (@zi)); let zcs := (@zcr (@zn) (@zq)); let zct := (@zcq (@zcs)); let zcu := (@zx (nat_lit 11) (@_root_.instOfNatNat (nat_lit 11))); let zcv := (@zw (@zcu)); let zcw := (@dc3 (@zbw)); let zcx := (@StackProcedure.DegreeCertificate.numeral (nat_lit 1)); let zcy := (@dc1 (@zcu)); let zcz := (@dc0 (@zcp (@zct)) (@zcv) (@zbf) (@zbx) (@zbu (@zct) (@zbf) (@zbx) (@zby) (@zcw (@zcs) (@zbx) (@zbx) (@zbz) (@zcx))) (@zcy)); let zcA := (@zbD (@zck) (@zbf) (@zbf) (@dc5) (@zcz)); let zcB := (@zx (nat_lit 7) (@_root_.instOfNatNat (nat_lit 7))); let zcC := (@zw (@zcB)); let zcD := (@dc0 (@zt (@zcC) (@zB))); let zcE := (@dc1 (@zcB)); let zcF := (@dc3 (@zcC) (@zB) (@zbx) (@zbf) (@zcE) (@dc5)); let zcG := (@zcD (@zcv) (@zbf) (@zbx) (@zcF) (@zcy)); let zcH := (@dc0 (@zb (@zck) (@zcn)) (@zI (@zco) (@zcl)) (@zbf) (@zbf) (@dc0 (@zck) (@zcn) (@zbf) (@zbf) (@zcz) (@dc0 (@zcm) (@zG) (@zbf) (@zbx) (@zbB (@zcl) (@zbx) (@zbf) (@zbC) (@zcA)) (@zbF))) (@dc2 (@zco) (@zcl) (@zbf) (@zbf) (@zcG) (@zcA))); let zcI := (@zbD (@zcf) (@zbf) (@zbf) (@dc5) (@zcH)); let zcJ := (@ze (@zc) (@zi) (@zh)); let zcK := (@zcJ ((@zp) :) (@zr)); let zcL := (@zcq (@zcK)); let zcM := (@zt (@zG) (@zB)); let zcN := (@dc0 (@zcM)); let zcO := (@_root_.HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@_root_.instHAdd.{0} Nat (@_root_.instAddNat))); let zcP := (@_root_.List.length.{0} Bool); let zcQ := (@zcO (@zcP (@zh (@zo))) (@zF)); let zcR := (@dc3 (@zG) (@zB) (@zbx) (@zbf) (@zbF) (@dc5)); let zcS := (@zcN (@zw (@zcQ)) (@zbf) (@zbx) (@zcR) (@dc1 (@zcQ))); let zcT := (@dc0 (@zb (@zcf) (@zci)) (@zI (@zcj) (@zcg)) (@zbf) (@zbf) (@dc0 (@zcf) (@zci) (@zbf) (@zbf) (@zcH) (@dc0 (@zch) (@zG) (@zbf) (@zbx) (@zbB (@zcg) (@zbx) (@zbf) (@zbC) (@zcI)) (@zbF))) (@dc2 (@zcj) (@zcg) (@zbf) (@zbf) (@dc0 (@zcp (@zcL)) (@zcv) (@zbf) (@zbx) (@zbu (@zcL) (@zbf) (@zbf) (@zby) (@zcw (@zcK) (@zbx) (@zbf) (@zbz) (@zcS))) (@zcy)) (@zcI))); let zcU := (@zbD (@zbX) (@zbf) (@zbf) (@dc5) (@zcT)); let zcV := (@dc2 (@zcc)); let zcW := (@dc0 (@zb (@zbj) (@zbm)) (@zI (@zbq) (@zbk)) (@zbf) (@zbf) (@dc0 (@zbj) (@zbm) (@zbf) (@zbf) (@zbA) (@dc0 (@zbl) (@zG) (@zbf) (@zbx) (@zbB (@zbk) (@zbx) (@zbf) (@zbC) (@zbE)) (@zbF))) (@dc2 (@zbq) (@zbk) (@zbf) (@zbf) (@dc0 (@zb (@zbX) (@zca)) (@zcd (@zbY)) (@zbf) (@zbf) (@dc0 (@zbX) (@zca) (@zbf) (@zbf) (@zcT) (@dc0 (@zbZ) (@zG) (@zbf) (@zbx) (@zbB (@zbY) (@zbx) (@zbf) (@zbC) (@zcU)) (@zbF))) (@zcV (@zbY) (@zbf) (@zbf) (@zcG) (@zcU))) (@zbE))); let zcX := (@zbD (@zs) (@zbf) (@zbf) (@dc5) (@zcW)); let zcY := (@zJ (@zg)); let zcZ := (@zcY (@zk) (@zk)); let zda := (@_root_.Function.comp.{1, 1, 1} (@zg)); let zdb := (@_root_.Prod.{0, 0} Nat (@zg)); let zdc := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.listScan (@zc) (@zc) (@zS)); let zdd := (@(fun (_pt_v12 : (@zdb)) => (@_root_.Nat.iterate.{1} (@zg) (@zdc) (@_root_.Prod.fst.{0, 0} Nat (@zg) (@_pt_v12)) (@_root_.Prod.snd.{0, 0} Nat (@zg) (@_pt_v12))))); let zde := (@_root_.Prod.mk.{0, 0} Nat (@zg)); let zdf := (@zda (@zd)); let zdg := (@(fun (_pt_v14 : (@zd)) => (@zcP (@zi (@_pt_v14))))); let zdh := (@zdf Nat ((@zdg) :) (@zY)); let zdi := (@_root_.id.{1} (@zg)); let zdj := (@(fun (_pt_v13 : (@zg)) => (@zde (@zdh (@_pt_v13)) (@zdi (@_pt_v13))))); let zdk := (@dc12 (@zg)); let zdl := (@(fun («n» : Nat) => (@_root_.List.replicate.{0} Bool (@«n») Bool.true))); let zdm := (@dc38 Nat (@zg) ((@zdl) :) (@zk)); let zdn := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.listScanP (@zc) (@zc) (@zh) (@zh) (@zS) (@zo) (@zbd)); let zdo := (@_root_.OfNat.ofNat.{0} (@za) (nat_lit 1) (@_root_.One.toOfNat1.{0} (@za) (@_root_.Polynomial.instOne.{0} Nat (@_root_.Nat.instSemiring)))); let zdp := (@zb (@zcM) (@zdo)); let zdq := (@zb (@zdp) (@zB)); let zdr := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.iterate (@zg) (@zk) (@zdc) (@zdn) (@zdq) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.foldList._proof_3 (@zc) (@zc) (@zh) (@zh) (@zS) (@zB) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.listJoinWords._proof_2))); let zds := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.pair (@zg)); let zdt := (@zdk (@zd)); let zdu := (@(fun (_pt_v16 : (@zd)) => (@zh (@zi (@_pt_v16))))); let zdv := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.precompose (@zc) Nat (@zd) (@zh) ((@zdl) :) (@zcP) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.length) (@zi)); let zdw := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.first (@zd) (@zc) (@zi) (@zh)); let zdx := (@zdt Nat (@zk) ((@zdu) :) ((@zdl) :) (@zY) ((@zdg) :) (@zdv) (@zdw)); let zdy := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.identity (@zg) (@zk)); let zdz := (@zds Nat (@zg) (@zk) ((@zdl) :) (@zk) (@zdh) (@zdi) (@zdx) (@zdy)); let zdA := (@zcZ (@zda (@zdb) (@zg) ((@zdd) :) ((@zdj) :)) (@zdk (@zdb) (@zg) (@zk) (@zdm) (@zk) ((@zdj) :) ((@zdd) :) (@zdr) (@zdz))); let zdB := (@zC (@zdA)); let zdC := (@zA (@zdB)); let zdD := (@zb (@zdC) (@zG)); let zdE := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.second (@zd) (@zc) (@zi) (@zh)); let zdF := (@zK (@zW) (@zdE)); let zdG := (@zJ (@zdb) (@zk) (@zdm) ((@zdj) :) (@zdz)); let zdH := (@zC (@zdG)); let zdI := (@zA (@zdH)); let zdJ := (@zb (@zdI) (@zG)); let zdK := (@dc8 (@zdb)); let zdL := (@zdK (@zg) (@zdm) (@zk) ((@zdd) :) (@zdr)); let zdM := (@_root_.Prod.{0, 0} (@zg)); let zdN := (@zdM (@zg)); let zdO := (@dc38 (@zg)); let zdP := (@zdO (@zg) (@zk) (@zk)); let zdQ := (@_root_.Prod.mk.{0, 0} (@zg)); let zdR := (@zJ (@zdN) (@zk) (@zdP) ((@(fun (_pt_v17 : (@zg)) => (@zdQ (@zg) (@_pt_v17) (@_pt_v17)))) :) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.duplicate (@zg) (@zk))); let zdS := (@zC (@zdR)); let zdT := (@zA (@zdS)); let zdU := (@zb (@zdT) (@zG)); let zdV := (@dc0 (@zb (@zdR) (@zdU))); let zdW := (@dc8 (@zdN)); let zdX := (@zdW (@zdb) (@zdP) (@zdm)); let zdY := (@_root_.Prod.fst.{0, 0} (@zg)); let zdZ := (@zdY (@zg)); let zea := (@_root_.Prod.snd.{0, 0} (@zg)); let zeb := (@zea (@zg)); let zec := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.parallel (@zg)); let zed := (@zdX ((@(fun (_pt_v18 : (@zdN)) => (@zde (@zdh (@zdZ (@_pt_v18))) (@zdi (@zeb (@_pt_v18)))))) :) (@zec Nat (@zg) (@zk) ((@zdl) :) (@zk) (@zdh) (@zg) (@zk) (@zdi) (@zdx) (@zdy))); let zee := (@zbD (@zdR) (@zbf) (@zbf) (@dc5) (@zbA)); let zef := (@dc0 (@zdR) (@zdU) (@zbf) (@zbf) (@zbA) (@dc0 (@zdT) (@zG) (@zbf) (@zbx) (@zbB (@zdS) (@zbx) (@zbf) (@zbC) (@zee)) (@zbF))); let zeg := (@zdM Nat); let zeh := (@zdO Nat (@zk) ((@zdl) :)); let zei := (@zdW (@zeg) (@zdP) (@zeh)); let zej := (@_root_.Function.comp.{1, 1, 1} (@zdN)); let zek := (@(fun (_pt_v19 : (@zeg)) => (@zdQ Nat (@zdi (@zdY Nat (@_pt_v19))) (@zea Nat (@_pt_v19))))); let zel := (@_root_.Prod.swap.{0, 0} Nat (@zg)); let zem := (@(fun (_pt_v20 : (@zdN)) => (@zde (@zdh (@zdZ (@_pt_v20))) (@zeb (@_pt_v20))))); let zen := (@zej (@zdb) (@zeg) (@zel) ((@zem) :)); let zeo := (@dc12 (@zdN)); let zep := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.left (@zg)); let zeq := (@zep (@zg)); let zer := (@zeq Nat (@zk) (@zk) (@zdi) (@zdy) ((@zdl) :)); let zes := (@dc32 Nat (@zg) ((@zdl) :) (@zk)); let zet := (@zep Nat (@zg) (@zk) ((@zdl) :) (@zdh) (@zdx) (@zk)); let zeu := (@zeo (@zdb) (@zeg) (@zdP) (@zdm) (@zeh) ((@zem) :) (@zel) (@zes) (@zet)); let zev := (@zei (@zej (@zeg) (@zeg) ((@zek) :) (@zen)) (@zeo (@zeg) (@zeg) (@zdP) (@zeh) (@zeh) (@zen) ((@zek) :) (@zer) (@zeu))); let zew := (@zC (@zev)); let zex := (@zA (@zew)); let zey := (@zb (@zex) (@zG)); let zez := (@dc8 (@zeg)); let zeA := (@_root_.Prod.swap.{0, 0} (@zg)); let zeB := (@dc32 (@zg)); let zeC := (@zez (@zdb) (@zeh) (@zdm) (@zeA Nat) (@zeB Nat (@zk) ((@zdl) :))); let zeD := (@zei (@zen) (@zeu)); let zeE := (@zC (@zeD)); let zeF := (@zA (@zeE)); let zeG := (@zb (@zeF) (@zG)); let zeH := (@zez (@zeg) (@zeh) (@zeh) ((@zek) :) (@zer)); let zeI := (@zdX ((@zem) :) (@zet)); let zeJ := (@zC (@zeI)); let zeK := (@zA (@zeJ)); let zeL := (@zb (@zeK) (@zG)); let zeM := (@zdK (@zeg) (@zdm) (@zeh) (@zel) (@zes)); let zeN := (@zJ Nat (@zk) ((@zdl) :) (@zdh) (@zdx)); let zeO := (@zcq (@zeN)); let zeP := (@zJ (@zd) (@zk)); let zeQ := (@zeP ((@zdu) :) (@zY) (@zdw)); let zeR := (@zC (@zeQ)); let zeS := (@zA (@zeR)); let zeT := (@zb (@zeS) (@zG)); let zeU := (@ze Nat ((@zdu) :) ((@zdl) :) ((@zdg) :) (@zdv)); let zeV := (@zcD (@zcC) (@zbf) (@zbx) (@zcF) (@zcE)); let zeW := (@zbD (@zeQ) (@zbf) (@zbf) (@dc5) (@zeV)); let zeX := (@zcN (@zdo) (@zbf) (@zbx) (@zcR) (@zcx)); let zeY := (@dc0 (@zcp (@zeO)) (@zcv) (@zbf) (@zbx) (@zbu (@zeO) (@zbf) (@zbf) (@zby) (@zcw (@zeN) (@zbx) (@zbf) (@zbz) (@dc0 (@zb (@zeQ) (@zeT)) (@zI (@zeU) (@zeR)) (@zbf) (@zbf) (@dc0 (@zeQ) (@zeT) (@zbf) (@zbf) (@zeV) (@dc0 (@zeS) (@zG) (@zbf) (@zbx) (@zbB (@zeR) (@zbx) (@zbf) (@zbC) (@zeW)) (@zbF))) (@dc2 (@zeU) (@zeR) (@zbf) (@zbf) (@zeX) (@zeW))))) (@zcy)); let zeZ := (@zbD (@zeI) (@zbf) (@zbf) (@dc5) (@zeY)); let zfa := (@dc0 (@zb (@zeI) (@zeL)) (@zI (@zeM) (@zeJ)) (@zbf) (@zbf) (@dc0 (@zeI) (@zeL) (@zbf) (@zbf) (@zeY) (@dc0 (@zeK) (@zG) (@zbf) (@zbx) (@zbB (@zeJ) (@zbx) (@zbf) (@zbC) (@zeZ)) (@zbF))) (@dc2 (@zeM) (@zeJ) (@zbf) (@zbf) (@zcG) (@zeZ))); let zfb := (@zbD (@zeD) (@zbf) (@zbf) (@dc5) (@zfa)); let zfc := (@zcZ (@zdi) (@zdy)); let zfd := (@zcq (@zfc)); let zfe := (@dc0 (@zcp (@zfd)) (@zcv) (@zbf) (@zbx) (@zbu (@zfd) (@zbf) (@zbx) (@zby) (@zcw (@zfc) (@zbx) (@zbx) (@zbz) (@zcx))) (@zcy)); let zff := (@dc0 (@zb (@zeD) (@zeG)) (@zI (@zeH) (@zeE)) (@zbf) (@zbf) (@dc0 (@zeD) (@zeG) (@zbf) (@zbf) (@zfa) (@dc0 (@zeF) (@zG) (@zbf) (@zbx) (@zbB (@zeE) (@zbx) (@zbf) (@zbC) (@zfb)) (@zbF))) (@dc2 (@zeH) (@zeE) (@zbf) (@zbf) (@zfe) (@zfb))); let zfg := (@zbD (@zev) (@zbf) (@zbf) (@dc5) (@zff)); let zfh := (@zdV (@zI (@zed) (@zdS)) (@zbf) (@zbf) (@zef) (@dc2 (@zed) (@zdS) (@zbf) (@zbf) (@dc0 (@zb (@zev) (@zey)) (@zI (@zeC) (@zew)) (@zbf) (@zbf) (@dc0 (@zev) (@zey) (@zbf) (@zbf) (@zff) (@dc0 (@zex) (@zG) (@zbf) (@zbx) (@zbB (@zew) (@zbx) (@zbf) (@zbC) (@zfg)) (@zbF))) (@dc2 (@zeC) (@zew) (@zbf) (@zbf) (@zcG) (@zfg))) (@zee))); let zfi := (@zbD (@zdG) (@zbf) (@zbf) (@dc5) (@zfh)); let zfj := (@zt (@zcv) (@zB)); let zfk := (@zcZ (@zdc)); let zfl := (@zfk (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.inplace (@zg) (@zk) (@zdc) (@zdn))); let zfm := (@zI (@zfl) (@zdq)); let zfn := (@zb (@zfm) (@zdo)); let zfo := (@zt (@zB) (@zfn)); let zfp := (@zx (nat_lit 9) (@_root_.instOfNatNat (nat_lit 9))); let zfq := (@dc0 (@zfj)); let zfr := (@dc3 (@zcv) (@zB) (@zbx) (@zbf) (@zcy) (@dc5)); let zfs := (@zcq (@zB)); let zft := (@zb (@zfs)); let zfu := (@zx (nat_lit 5) (@_root_.instOfNatNat (nat_lit 5))); let zfv := (@zw (@zfu)); let zfw := (@zt (@zfv)); let zfx := (@zfk (@zdn)); let zfy := (@zfw (@zfx)); let zfz := (@dc0 (@zfs)); let zfA := (@zcw (@zB) (@zbx) (@zbf) (@zbz) (@dc5)); let zfB := (@dc3 (@zfv)); let zfC := (@dc1 (@zfu)); let zfD := (@_root_.Prod.{0, 0} Bool (@zg)); let zfE := (@dc38 Bool (@zg) (@dc7) (@zk)); let zfF := (@_root_.Prod.mk.{0, 0} Bool (@zg)); let zfG := (@_root_.List.isEmpty.{0} (@zc)); let zfH := (@zdf Bool (@zfG) (@zY)); let zfI := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.listEmpty (@zc) (@zh)); let zfJ := (@zdt Bool (@zk) (@zi) (@dc7) (@zY) (@zfG) (@zfI) (@zdw)); let zfK := (@zJ (@zfD) (@zk) (@zfE) ((@(fun (_pt_v21 : (@zg)) => (@zfF (@zfH (@_pt_v21)) (@zdi (@_pt_v21))))) :) (@zds Bool (@zg) (@zk) (@dc7) (@zk) (@zfH) (@zdi) (@zfJ) (@zdy))); let zfL := (@zC (@zfK)); let zfM := (@zA (@zfL)); let zfN := (@zb (@zfM) (@zG)); let zfO := (@dc8 (@zfD)); let zfP := (@zfO (@zg)); let zfQ := (@_root_.ite.{1} (@zg)); let zfR := (@_root_.Eq.{1} Bool); let zfS := (@_root_.Prod.fst.{0, 0} Bool (@zg)); let zfT := (@_root_.Prod.snd.{0, 0} Bool (@zg)); let zfU := (@_root_.List.tail.{0} (@zc)); let zfV := (@zdf (@zd) (@zfU) (@zY)); let zfW := (@(fun («xs» : (@zd)) => (@_root_.List.headD.{0} (@zc) (@«xs») (@zo)))); let zfX := (@zdf (@zc) ((@zfW) :) (@zY)); let zfY := (@(fun (_pt_v23 : (@zg)) => (@zU (@zfX (@_pt_v23)) (@zW (@_pt_v23))))); let zfZ := (@zda (@zM) (@zc) (@zS) ((@zfY) :)); let zga := (@(fun (_pt_v25 : (@zg)) => (@zm (@zfV (@_pt_v25)) (@zfZ (@_pt_v25))))); let zgb := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.listTail (@zc) (@zh)); let zgc := (@zdt (@zd) (@zk) (@zi) (@zi) (@zY) (@zfU) (@zgb) (@zdw)); let zgd := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.listHead (@zc) (@zh) (@zo)); let zge := (@zdt (@zc) (@zk) (@zi) (@zh) (@zY) ((@zfW) :) (@zgd) (@zdw)); let zgf := (@zds (@zc) (@zc) (@zk) (@zh) (@zh) (@zfX) (@zW) (@zge) (@zdE)); let zgg := (@zdk (@zM) (@zc) (@zk) (@zba) (@zh) ((@zfY) :) (@zS) (@zbd) (@zgf)); let zgh := (@zds (@zd) (@zc) (@zk) (@zi) (@zh) (@zfV) (@zfZ) (@zgc) (@zgg)); let zgi := (@zfP (@zfE) (@zk) ((@(fun (_pt_v22 : (@zfD)) => (@(let zgj := (@zfS (@_pt_v22)); let zgk := (@zfT (@_pt_v22)); (@zfQ (@zfR (@zgj) Bool.true) (@_root_.instDecidableEqBool (@zgj) Bool.true) (@zdi (@zgk)) (@zm (@zfV (@zgk)) (@zfZ (@zgk)))))))) :) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.choose (@zg) (@zg) (@zk) (@zk) ((@zga) :) (@zdi) (@zgh) (@zdy))); let zgl := (@zdW (@zfD) (@zdP) (@zfE)); let zgm := (@zgl ((@(fun (_pt_v26 : (@zdN)) => (@zfF (@zfH (@zdZ (@_pt_v26))) (@zdi (@zeb (@_pt_v26)))))) :) (@zec Bool (@zg) (@zk) (@dc7) (@zk) (@zfH) (@zg) (@zk) (@zdi) (@zfJ) (@zdy))); let zgn := (@zdM Bool); let zgo := (@zdO Bool (@zk) (@dc7)); let zgp := (@zdW (@zgn) (@zdP) (@zgo)); let zgq := (@(fun (_pt_v27 : (@zgn)) => (@zdQ Bool (@zdi (@zdY Bool (@_pt_v27))) (@zea Bool (@_pt_v27))))); let zgr := (@_root_.Prod.swap.{0, 0} Bool (@zg)); let zgs := (@(fun (_pt_v28 : (@zdN)) => (@zfF (@zfH (@zdZ (@_pt_v28))) (@zeb (@_pt_v28))))); let zgt := (@zej (@zfD) (@zgn) (@zgr) ((@zgs) :)); let zgu := (@zeq Bool (@zk) (@zk) (@zdi) (@zdy) (@dc7)); let zgv := (@dc32 Bool (@zg) (@dc7) (@zk)); let zgw := (@zep Bool (@zg) (@zk) (@dc7) (@zfH) (@zfJ) (@zk)); let zgx := (@zeo (@zfD) (@zgn) (@zdP) (@zfE) (@zgo) ((@zgs) :) (@zgr) (@zgv) (@zgw)); let zgy := (@zgp (@zej (@zgn) (@zgn) ((@zgq) :) (@zgt)) (@zeo (@zgn) (@zgn) (@zdP) (@zgo) (@zgo) (@zgt) ((@zgq) :) (@zgu) (@zgx))); let zgz := (@zC (@zgy)); let zgA := (@zA (@zgz)); let zgB := (@zb (@zgA) (@zG)); let zgC := (@dc8 (@zgn)); let zgD := (@zgC (@zfD) (@zgo) (@zfE) (@zeA Bool) (@zeB Bool (@zk) (@dc7))); let zgE := (@zgp (@zgt) (@zgx)); let zgF := (@zC (@zgE)); let zgG := (@zA (@zgF)); let zgH := (@zb (@zgG) (@zG)); let zgI := (@zgC (@zgn) (@zgo) (@zgo) ((@zgq) :) (@zgu)); let zgJ := (@zgl ((@zgs) :) (@zgw)); let zgK := (@zC (@zgJ)); let zgL := (@zA (@zgK)); let zgM := (@zb (@zgL) (@zG)); let zgN := (@zfO (@zgn) (@zfE) (@zgo) (@zgr) (@zgv)); let zgO := (@zJ Bool (@zk) (@dc7) (@zfH) (@zfJ)); let zgP := (@zcq (@zgO)); let zgQ := (@zeP (@zi)); let zgR := (@zgQ (@zY) (@zdw)); let zgS := (@zC (@zgR)); let zgT := (@zA (@zgS)); let zgU := (@zb (@zgT) (@zG)); let zgV := (@dc0 (@zb (@zgR) (@zgU))); let zgW := (@ze Bool (@zi) (@dc7) (@zfG) (@zfI)); let zgX := (@zbD (@zgR) (@zbf) (@zbf) (@dc5) (@zeV)); let zgY := (@dc0 (@zgR) (@zgU) (@zbf) (@zbf) (@zeV) (@dc0 (@zgT) (@zG) (@zbf) (@zbx) (@zbB (@zgS) (@zbx) (@zbf) (@zbC) (@zgX)) (@zbF))); let zgZ := (@_root_.Sum.{0, 0} Unit (@zbG)); let zha := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.sumCode Unit (@zbG) (@dc34) (@zbH)); let zhb := (@ze (@zgZ) (@zi) (@zha) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.listView (@zc)) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.listUncons (@zc) (@zh))); let zhc := (@zC (@zhb)); let zhd := (@zA (@zhc)); let zhe := (@zb (@zhd) (@zG)); let zhf := (@dc0 (@zb (@zhb) (@zhe))); let zhg := (@dc8 (@zgZ)); let zhh := (@_root_.Sum.elim.{0, 0, 1} Unit (@zbG)); let zhi := (@(fun (_pt_v29 : Unit) => Bool.true)); let zhj := (@(fun (_pt_v30 : (@zbG)) => Bool.false)); let zhk := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.casesSum Unit (@zbG)); let zhl := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.constant Unit); let zhm := (@zhl Bool (@dc34) (@dc7) Bool.true); let zhn := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.constant (@zbG) Bool (@zbH) (@dc7) Bool.false); let zho := (@zhg Bool (@zha) (@dc7) (@zhh Bool ((@zhi) :) ((@zhj) :)) (@zhk Bool (@dc34) (@zbH) (@dc7) ((@zhi) :) ((@zhj) :) (@zhm) (@zhn))); let zhp := (@zbD (@zhb) (@zbf) (@zbx) (@dc5) (@zcx)); let zhq := (@dc0 (@zhb) (@zhe) (@zbx) (@zbf) (@zcx) (@dc0 (@zhd) (@zG) (@zbf) (@zbx) (@zbB (@zhc) (@zbx) (@zbf) (@zbC) (@zhp)) (@zbF))); let zhr := (@dc8 Unit); let zhs := (@zhr Bool (@dc34) (@dc7) ((@zhi) :)); let zht := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.shared Unit); let zhu := (@zhs (@zht Bool (@dc34) (@dc7) ((@zhi) :) (@zhm))); let zhv := (@zcb Bool (@zbH) (@dc7) ((@zhj) :)); let zhw := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.shared (@zbG)); let zhx := (@zhv (@zhw Bool (@zbH) (@dc7) ((@zhj) :) (@zhn))); let zhy := (@zhs (@zhm)); let zhz := (@zfw (@zhy)); let zhA := (@zcO (@zcP (@dc7 Bool.true)) (@zF)); let zhB := (@zhv (@zhn)); let zhC := (@zfw (@zhB)); let zhD := (@zcO (@zcP (@dc7 Bool.false)) (@zF)); let zhE := (@dc0 (@zcp (@zgP)) (@zcv) (@zbf) (@zbx) (@zbu (@zgP) (@zbf) (@zbf) (@zby) (@zcw (@zgO) (@zbx) (@zbf) (@zbz) (@zgV (@zI (@zgW) (@zgS)) (@zbf) (@zbf) (@zgY) (@dc2 (@zgW) (@zgS) (@zbf) (@zbf) (@zhf (@zI (@zho) (@zhc)) (@zbf) (@zbf) (@zhq) (@dc2 (@zho) (@zhc) (@zbf) (@zbf) (@dc0 (@zb (@zhu) (@zhx)) (@zdo) (@zbf) (@zbx) (@dc0 (@zhu) (@zhx) (@zbf) (@zbf) (@dc0 (@zft (@zhz)) (@zz) (@zbf) (@zbx) (@zfz (@zhz) (@zbf) (@zbf) (@zfA) (@zfB (@zhy) (@zbx) (@zbf) (@zfC) (@zcN (@zw (@zhA)) (@zbf) (@zbx) (@zcR) (@dc1 (@zhA))))) (@zbC)) (@dc0 (@zft (@zhC)) (@zz) (@zbf) (@zbx) (@zfz (@zhC) (@zbf) (@zbf) (@zfA) (@zfB (@zhB) (@zbx) (@zbf) (@zfC) (@zcN (@zw (@zhD)) (@zbf) (@zbx) (@zcR) (@dc1 (@zhD))))) (@zbC))) (@zcx)) (@zhp))) (@zgX))))) (@zcy)); let zhF := (@zbD (@zgJ) (@zbf) (@zbf) (@dc5) (@zhE)); let zhG := (@dc0 (@zb (@zgJ) (@zgM)) (@zI (@zgN) (@zgK)) (@zbf) (@zbf) (@dc0 (@zgJ) (@zgM) (@zbf) (@zbf) (@zhE) (@dc0 (@zgL) (@zG) (@zbf) (@zbx) (@zbB (@zgK) (@zbx) (@zbf) (@zbC) (@zhF)) (@zbF))) (@dc2 (@zgN) (@zgK) (@zbf) (@zbf) (@zcG) (@zhF))); let zhH := (@zbD (@zgE) (@zbf) (@zbf) (@dc5) (@zhG)); let zhI := (@dc0 (@zb (@zgE) (@zgH)) (@zI (@zgI) (@zgF)) (@zbf) (@zbf) (@dc0 (@zgE) (@zgH) (@zbf) (@zbf) (@zhG) (@dc0 (@zgG) (@zG) (@zbf) (@zbx) (@zbB (@zgF) (@zbx) (@zbf) (@zbC) (@zhH)) (@zbF))) (@dc2 (@zgI) (@zgF) (@zbf) (@zbf) (@zfe) (@zhH))); let zhJ := (@zbD (@zgy) (@zbf) (@zbf) (@dc5) (@zhI)); let zhK := (@zdV (@zI (@zgm) (@zdS)) (@zbf) (@zbf) (@zef) (@dc2 (@zgm) (@zdS) (@zbf) (@zbf) (@dc0 (@zb (@zgy) (@zgB)) (@zI (@zgD) (@zgz)) (@zbf) (@zbf) (@dc0 (@zgy) (@zgB) (@zbf) (@zbf) (@zhI) (@dc0 (@zgA) (@zG) (@zbf) (@zbx) (@zbB (@zgz) (@zbx) (@zbf) (@zbC) (@zhJ)) (@zbF))) (@dc2 (@zgD) (@zgz) (@zbf) (@zbf) (@zcG) (@zhJ))) (@zee))); let zhL := (@zbD (@zfK) (@zbf) (@zbf) (@dc5) (@zhK)); let zhM := (@_root_.List.cons.{0} Bool); let zhN := (@zhM Bool.false); let zhO := (@(fun (_pt_v32 : (@zfD)) => (@zhM (@zfS (@_pt_v32)) (@zhN (@zk (@zfT (@_pt_v32))))))); let zhP := (@zfO (@zfD) ((@(fun (_pt_v31 : (@zfD)) => (@zhM Bool.true (@zhM (@zfS (@_pt_v31)) (@zhN (@zk (@zfT (@_pt_v31)))))))) :) ((@zhO) :) (@_root_.id.{1} (@zfD)) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.unprefix (@zfD) ((@zhO) :) Bool.true)); let zhQ := (@zC (@zhP)); let zhR := (@zA (@zhQ)); let zhS := (@zb (@zhR) (@zG)); let zhT := (@zda (@zg) (@zg)); let zhU := (@zhT (@zdi) (@zdi)); let zhV := (@zhT ((@zga) :) (@zdi)); let zhW := (@(fun (_pt_v34 : (@zg)) => (@zhN (@zk (@_pt_v34))))); let zhX := (@zdk (@zg) (@zg) ((@zhW) :) (@zk) (@zk) (@zdi)); let zhY := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.unprefix (@zg) (@zk) Bool.false); let zhZ := (@zhX ((@zga) :) (@zgh) (@zhY)); let zia := (@zhX (@zdi) (@zdy) (@zhY)); let zib := (@zfP ((@zhO) :) (@zk) ((@(fun (_pt_v33 : (@zfD)) => (@(let zic := (@zfS (@_pt_v33)); let zid := (@zfT (@_pt_v33)); (@zfQ (@zfR (@zic) Bool.true) (@_root_.instDecidableEqBool (@zic) Bool.true) (@zhU (@zid)) (@zhV (@zid))))))) :) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.chooseBit (@zg) (@zg) ((@zhW) :) (@zk) (@zhV) (@zhU) (@zhZ) (@zia))); let zie := (@zbD (@zhP) (@zbf) (@zbx) (@dc5) (@zbF)); let zif := (@zcY ((@zhW) :) (@zk)); let zig := (@zif (@zhV)); let zih := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.shared (@zg) (@zg) ((@zhW) :) (@zk)); let zii := (@zig (@zih (@zhV) (@zhZ))); let zij := (@zif (@zhU)); let zik := (@zij (@zih (@zhU) (@zia))); let zil := (@zig (@zhZ)); let zim := (@zfw (@zil)); let zin := (@zif (@zdi) (@zhY)); let zio := (@zC (@zin)); let zip := (@zA (@zio)); let ziq := (@zb (@zip) (@zG)); let zir := (@dc0 (@zb (@zin) (@ziq))); let zis := (@zcZ ((@zga) :) (@zgh)); let zit := (@zbD (@zin) (@zbf) (@zbx) (@dc5) (@zbF)); let ziu := (@dc0 (@zin) (@ziq) (@zbx) (@zbf) (@zbF) (@dc0 (@zip) (@zG) (@zbf) (@zbx) (@zbB (@zio) (@zbx) (@zbf) (@zbC) (@zit)) (@zbF))); let ziv := (@zdW (@zg) (@zdP) (@zk) ((@(fun (_pt_v35 : (@zdN)) => (@zm (@zfV (@zdZ (@_pt_v35))) (@zfZ (@zeb (@_pt_v35)))))) :) (@zec (@zd) (@zg) (@zk) (@zi) (@zk) (@zfV) (@zc) (@zh) (@zfZ) (@zgc) (@zgg))); let ziw := (@zdM (@zd)); let zix := (@(fun (_pt_v36 : (@ziw)) => (@zbK (@zfZ (@zdY (@zd) (@_pt_v36))) (@zea (@zd) (@_pt_v36))))); let ziy := (@zf (@zg)); let ziz := (@zbM (@zg)); let ziA := (@(fun (_pt_v37 : (@zdN)) => (@zl (@zg) (@zfV (@zdZ (@_pt_v37))) (@zeb (@_pt_v37))))); let ziB := (@zej (@ziy) (@ziw) (@ziz) ((@ziA) :)); let ziC := (@zdO (@zd) (@zk) (@zi)); let ziD := (@zep (@zc)); let ziE := (@ziD (@zd) (@zk) (@zh) (@zfZ) (@zgg) (@zi)); let ziF := (@zj (@zg) (@zi) (@zk)); let ziG := (@zbT (@zg) (@zi) (@zk)); let ziH := (@zep (@zd) (@zg) (@zk) (@zi) (@zfV) (@zgc) (@zk)); let ziI := (@zeo (@ziy) (@ziw) (@zdP) (@ziF) (@ziC) ((@ziA) :) (@ziz) (@ziG) (@ziH)); let ziJ := (@zdW (@zbG) (@zdP) (@zbH) (@zej (@ziw) (@zbG) ((@zix) :) (@ziB)) (@zeo (@ziw) (@zbG) (@zdP) (@ziC) (@zbH) (@ziB) ((@zix) :) (@ziE) (@ziI))); let ziK := (@zC (@ziJ)); let ziL := (@zA (@ziK)); let ziM := (@zb (@ziL) (@zG)); let ziN := (@zdW (@ziw) (@zdP) (@ziC) (@ziB) (@ziI)); let ziO := (@zC (@ziN)); let ziP := (@zA (@ziO)); let ziQ := (@zb (@ziP) (@zG)); let ziR := (@dc8 (@ziw) (@zbG) (@ziC) (@zbH) ((@zix) :) (@ziE)); let ziS := (@zdW (@ziy) (@zdP) (@ziF) ((@ziA) :) (@ziH)); let ziT := (@zC (@ziS)); let ziU := (@zA (@ziT)); let ziV := (@zb (@ziU) (@zG)); let ziW := (@dc8 (@ziy) (@ziw) (@ziF) (@ziC) (@ziz) (@ziG)); let ziX := (@zgQ (@zfV) (@zgc)); let ziY := (@zcq (@ziX)); let ziZ := (@zcr (@zfU) (@zgb)); let zja := (@_root_.List.nil.{0} (@zc)); let zjb := (@(fun (_pt_v38 : Unit) => (@zja))); let zjc := (@zO (@zd)); let zjd := (@zhl (@zd) (@dc34) (@zi) (@zja)); let zje := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.second (@zc) (@zd) (@zh) (@zi)); let zjf := (@zhg (@zd) (@zha) (@zi) (@zhh (@zd) ((@zjb) :) (@zjc)) (@zhk (@zd) (@dc34) (@zbH) (@zi) ((@zjb) :) (@zjc) (@zjd) (@zje))); let zjg := (@zhr (@zd) (@dc34) (@zi) ((@zjb) :)); let zjh := (@zjg (@zht (@zd) (@dc34) (@zi) ((@zjb) :) (@zjd))); let zji := (@zcb (@zd) (@zbH) (@zi) (@zjc)); let zjj := (@zji (@zhw (@zd) (@zbH) (@zi) (@zjc) (@zje))); let zjk := (@zjg (@zjd)); let zjl := (@zfw (@zjk)); let zjm := (@zcO (@zcP (@zi (@zja))) (@zF)); let zjn := (@zji (@zje)); let zjo := (@zfw (@zjn)); let zjp := (@zC (@zcc)); let zjq := (@zA (@zjp)); let zjr := (@zb (@zjq) (@zG)); let zjs := (@zbD (@zcc) (@zbf) (@zbf) (@dc5) (@zcG)); let zjt := (@dc0 (@zcp (@ziY)) (@zcv) (@zbf) (@zbx) (@zbu (@ziY) (@zbf) (@zbf) (@zby) (@zcw (@ziX) (@zbx) (@zbf) (@zbz) (@zgV (@zI (@ziZ) (@zgS)) (@zbf) (@zbf) (@zgY) (@dc2 (@ziZ) (@zgS) (@zbf) (@zbf) (@zhf (@zI (@zjf) (@zhc)) (@zbf) (@zbf) (@zhq) (@dc2 (@zjf) (@zhc) (@zbf) (@zbf) (@dc0 (@zb (@zjh) (@zjj)) (@zdo) (@zbf) (@zbx) (@dc0 (@zjh) (@zjj) (@zbf) (@zbf) (@dc0 (@zft (@zjl)) (@zz) (@zbf) (@zbx) (@zfz (@zjl) (@zbf) (@zbf) (@zfA) (@zfB (@zjk) (@zbx) (@zbf) (@zfC) (@zcN (@zw (@zjm)) (@zbf) (@zbx) (@zcR) (@dc1 (@zjm))))) (@zbC)) (@dc0 (@zft (@zjo)) (@zz) (@zbf) (@zbx) (@zfz (@zjo) (@zbf) (@zbf) (@zfA) (@zfB (@zjn) (@zbx) (@zbf) (@zfC) (@dc0 (@zb (@zcc) (@zjr)) (@zI (@zgR) (@zjp)) (@zbf) (@zbf) (@dc0 (@zcc) (@zjr) (@zbf) (@zbf) (@zcG) (@dc0 (@zjq) (@zG) (@zbf) (@zbx) (@zbB (@zjp) (@zbx) (@zbf) (@zbC) (@zjs)) (@zbF))) (@dc2 (@zgR) (@zjp) (@zbf) (@zbf) (@zeV) (@zjs))))) (@zbC))) (@zcx)) (@zhp))) (@zgX))))) (@zcy)); let zju := (@zbD (@ziS) (@zbf) (@zbf) (@dc5) (@zjt)); let zjv := (@dc0 (@zb (@ziS) (@ziV)) (@zI (@ziW) (@ziT)) (@zbf) (@zbf) (@dc0 (@ziS) (@ziV) (@zbf) (@zbf) (@zjt) (@dc0 (@ziU) (@zG) (@zbf) (@zbx) (@zbB (@ziT) (@zbx) (@zbf) (@zbC) (@zju)) (@zbF))) (@dc2 (@ziW) (@ziT) (@zbf) (@zbf) (@zcG) (@zju))); let zjw := (@zbD (@ziN) (@zbf) (@zbf) (@dc5) (@zjv)); let zjx := (@zK (@zfZ) (@zgg)); let zjy := (@zcq (@zjx)); let zjz := (@zJ (@zM) (@zk) (@zba) ((@zfY) :) (@zgf)); let zjA := (@zC (@zjz)); let zjB := (@zA (@zjA)); let zjC := (@zb (@zjB) (@zG)); let zjD := (@dc8 (@zM)); let zjE := (@zjD (@zc) (@zba) (@zh)); let zjF := (@zjE (@zS) (@zbd)); let zjG := (@zdW (@zM) (@zdP) (@zba)); let zjH := (@zjG ((@(fun (_pt_v39 : (@zdN)) => (@zU (@zfX (@zdZ (@_pt_v39))) (@zW (@zeb (@_pt_v39)))))) :) (@zec (@zc) (@zg) (@zk) (@zh) (@zk) (@zfX) (@zc) (@zh) (@zW) (@zge) (@zdE))); let zjI := (@zdM (@zc)); let zjJ := (@(fun (_pt_v40 : (@zjI)) => (@zU (@zW (@zdY (@zc) (@_pt_v40))) (@zea (@zc) (@_pt_v40))))); let zjK := (@zL (@zg)); let zjL := (@zQ (@zg)); let zjM := (@(fun (_pt_v41 : (@zdN)) => (@zT (@zg) (@zfX (@zdZ (@_pt_v41))) (@zeb (@_pt_v41))))); let zjN := (@zej (@zjK) (@zjI) (@zjL) ((@zjM) :)); let zjO := (@zdO (@zc) (@zk) (@zh)); let zjP := (@ziD (@zc) (@zk) (@zh) (@zW) (@zdE) (@zh)); let zjQ := (@zZ (@zg) (@zh) (@zk)); let zjR := (@zbb (@zg) (@zh) (@zk)); let zjS := (@ziD (@zg) (@zk) (@zh) (@zfX) (@zge) (@zk)); let zjT := (@zeo (@zjK) (@zjI) (@zdP) (@zjQ) (@zjO) ((@zjM) :) (@zjL) (@zjR) (@zjS)); let zjU := (@zjG (@zej (@zjI) (@zM) ((@zjJ) :) (@zjN)) (@zeo (@zjI) (@zM) (@zdP) (@zjO) (@zba) (@zjN) ((@zjJ) :) (@zjP) (@zjT))); let zjV := (@zC (@zjU)); let zjW := (@zA (@zjV)); let zjX := (@zb (@zjW) (@zG)); let zjY := (@zjD (@zM) (@zba) (@zba) (@zR) (@zbc)); let zjZ := (@zdW (@zjI) (@zdP) (@zjO) (@zjN) (@zjT)); let zka := (@zC (@zjZ)); let zkb := (@zA (@zka)); let zkc := (@zb (@zkb) (@zG)); let zkd := (@dc8 (@zjI) (@zM) (@zjO) (@zba) ((@zjJ) :) (@zjP)); let zke := (@zdW (@zjK) (@zdP) (@zjQ) ((@zjM) :) (@zjS)); let zkf := (@zC (@zke)); let zkg := (@zA (@zkf)); let zkh := (@zb (@zkg) (@zG)); let zki := (@dc8 (@zjK) (@zjI) (@zjQ) (@zjO) (@zjL) (@zjR)); let zkj := (@zK (@zfX) (@zge)); let zkk := (@zcq (@zkj)); let zkl := (@zcJ ((@zfW) :) (@zgd)); let zkm := (@(fun (_pt_v42 : Unit) => (@zo))); let zkn := (@zN (@zd)); let zko := (@zhl (@zc) (@dc34) (@zh) (@zo)); let zkp := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.first (@zc) (@zd) (@zh) (@zi)); let zkq := (@zhg (@zc) (@zha) (@zh) (@zhh (@zc) ((@zkm) :) (@zkn)) (@zhk (@zc) (@dc34) (@zbH) (@zh) ((@zkm) :) (@zkn) (@zko) (@zkp))); let zkr := (@zhr (@zc) (@dc34) (@zh) ((@zkm) :)); let zks := (@zkr (@zht (@zc) (@dc34) (@zh) ((@zkm) :) (@zko))); let zkt := (@zcb (@zc) (@zbH) (@zh) (@zkn)); let zku := (@zkt (@zhw (@zc) (@zbH) (@zh) (@zkn) (@zkp))); let zkv := (@zkr (@zko)); let zkw := (@zfw (@zkv)); let zkx := (@zkt (@zkp)); let zky := (@zfw (@zkx)); let zkz := (@dc0 (@zcp (@zkk)) (@zcv) (@zbf) (@zbx) (@zbu (@zkk) (@zbf) (@zbf) (@zby) (@zcw (@zkj) (@zbx) (@zbf) (@zbz) (@zgV (@zI (@zkl) (@zgS)) (@zbf) (@zbf) (@zgY) (@dc2 (@zkl) (@zgS) (@zbf) (@zbf) (@zhf (@zI (@zkq) (@zhc)) (@zbf) (@zbf) (@zhq) (@dc2 (@zkq) (@zhc) (@zbf) (@zbf) (@dc0 (@zb (@zks) (@zku)) (@zdo) (@zbf) (@zbx) (@dc0 (@zks) (@zku) (@zbf) (@zbf) (@dc0 (@zft (@zkw)) (@zz) (@zbf) (@zbx) (@zfz (@zkw) (@zbf) (@zbf) (@zfA) (@zfB (@zkv) (@zbx) (@zbf) (@zfC) (@zcS))) (@zbC)) (@dc0 (@zft (@zky)) (@zz) (@zbf) (@zbx) (@zfz (@zky) (@zbf) (@zbf) (@zfA) (@zfB (@zkx) (@zbx) (@zbf) (@zfC) (@zeV))) (@zbC))) (@zcx)) (@zhp))) (@zgX))))) (@zcy)); let zkA := (@zbD (@zke) (@zbf) (@zbf) (@dc5) (@zkz)); let zkB := (@dc0 (@zb (@zke) (@zkh)) (@zI (@zki) (@zkf)) (@zbf) (@zbf) (@dc0 (@zke) (@zkh) (@zbf) (@zbf) (@zkz) (@dc0 (@zkg) (@zG) (@zbf) (@zbx) (@zbB (@zkf) (@zbx) (@zbf) (@zbC) (@zkA)) (@zbF))) (@dc2 (@zki) (@zkf) (@zbf) (@zbf) (@zcG) (@zkA))); let zkC := (@zbD (@zjZ) (@zbf) (@zbf) (@dc5) (@zkB)); let zkD := (@zcq (@zdF)); let zkE := (@zJ (@zbG) (@zk) (@zbH) (@zbM (@zc)) (@zbT (@zc) (@zi) (@zh))); let zkF := (@zC (@zkE)); let zkG := (@zA (@zkF)); let zkH := (@zb (@zkG) (@zG)); let zkI := (@zbD (@zkE) (@zbf) (@zbf) (@dc5) (@zcG)); let zkJ := (@dc0 (@zb (@zkE) (@zkH)) (@zI (@zkx) (@zkF)) (@zbf) (@zbf) (@dc0 (@zkE) (@zkH) (@zbf) (@zbf) (@zcG) (@dc0 (@zkG) (@zG) (@zbf) (@zbx) (@zbB (@zkF) (@zbx) (@zbf) (@zbC) (@zkI)) (@zbF))) (@dc2 (@zkx) (@zkF) (@zbf) (@zbf) (@zeV) (@zkI))); let zkK := (@dc0 (@zb (@zjZ) (@zkc)) (@zI (@zkd) (@zka)) (@zbf) (@zbf) (@dc0 (@zjZ) (@zkc) (@zbf) (@zbf) (@zkB) (@dc0 (@zkb) (@zG) (@zbf) (@zbx) (@zbB (@zka) (@zbx) (@zbf) (@zbC) (@zkC)) (@zbF))) (@dc2 (@zkd) (@zka) (@zbf) (@zbf) (@dc0 (@zcp (@zkD)) (@zcv) (@zbf) (@zbx) (@zbu (@zkD) (@zbf) (@zbf) (@zby) (@zcw (@zdF) (@zbx) (@zbf) (@zbz) (@zkJ))) (@zcy)) (@zkC))); let zkL := (@zbD (@zjU) (@zbf) (@zbf) (@dc5) (@zkK)); let zkM := (@zdV (@zI (@zjH) (@zdS)) (@zbf) (@zbf) (@zef) (@dc2 (@zjH) (@zdS) (@zbf) (@zbf) (@dc0 (@zb (@zjU) (@zjX)) (@zI (@zjY) (@zjV)) (@zbf) (@zbf) (@dc0 (@zjU) (@zjX) (@zbf) (@zbf) (@zkK) (@dc0 (@zjW) (@zG) (@zbf) (@zbx) (@zbB (@zjV) (@zbx) (@zbf) (@zbC) (@zkL)) (@zbF))) (@dc2 (@zjY) (@zjV) (@zbf) (@zbf) (@zcG) (@zkL))) (@zee))); let zkN := (@zbD (@zjz) (@zbf) (@zbf) (@dc5) (@zkM)); let zkO := (@zC (@zjY)); let zkP := (@zA (@zkO)); let zkQ := (@zb (@zkP) (@zG)); let zkR := (@zjE ((@zP) :) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.append)); let zkS := (@zbD (@zjY) (@zbf) (@zbf) (@dc5) (@zcG)); let zkT := (@dc0 (@zb (@ziN) (@ziQ)) (@zI (@ziR) (@ziO)) (@zbf) (@zbf) (@dc0 (@ziN) (@ziQ) (@zbf) (@zbf) (@zjv) (@dc0 (@ziP) (@zG) (@zbf) (@zbx) (@zbB (@ziO) (@zbx) (@zbf) (@zbC) (@zjw)) (@zbF))) (@dc2 (@ziR) (@ziO) (@zbf) (@zbf) (@dc0 (@zcp (@zjy)) (@zcv) (@zbf) (@zbx) (@zbu (@zjy) (@zbf) (@zbf) (@zby) (@zcw (@zjx) (@zbx) (@zbf) (@zbz) (@dc0 (@zb (@zjz) (@zjC)) (@zI (@zjF) (@zjA)) (@zbf) (@zbf) (@dc0 (@zjz) (@zjC) (@zbf) (@zbf) (@zkM) (@dc0 (@zjB) (@zG) (@zbf) (@zbx) (@zbB (@zjA) (@zbx) (@zbf) (@zbC) (@zkN)) (@zbF))) (@dc2 (@zjF) (@zjA) (@zbf) (@zbf) (@dc0 (@zb (@zjY) (@zkQ)) (@zI (@zkR) (@zkO)) (@zbf) (@zbf) (@dc0 (@zjY) (@zkQ) (@zbf) (@zbf) (@zcG) (@dc0 (@zkP) (@zG) (@zbf) (@zbx) (@zbB (@zkO) (@zbx) (@zbf) (@zbC) (@zkS)) (@zbF))) (@dc2 (@zkR) (@zkO) (@zbf) (@zbf) (@zfq (@zbw) (@zbf) (@zbx) (@zfr) (@zbz)) (@zkS))) (@zkN))))) (@zcy)) (@zjw))); let zkU := (@zbD (@ziJ) (@zbf) (@zbf) (@dc5) (@zkT)); let zkV := (@zij (@zia)); let zkW := (@zfw (@zkV)); let zkX := (@dc0 (@zb (@zdG) (@zdJ)) (@zI (@zdL) (@zdH)) (@zbf) (@zF) (@dc0 (@zdG) (@zdJ) (@zbf) (@zbf) (@zfh) (@dc0 (@zdI) (@zG) (@zbf) (@zbx) (@zbB (@zdH) (@zbx) (@zbf) (@zbC) (@zfi)) (@zbF))) (@dc2 (@zdL) (@zdH) (@zF) (@zbf) (@dc0 (@zb (@zfj) (@zfo)) (@zw (@zfp)) (@zF) (@zbx) (@zfq (@zfo) (@zbf) (@zF) (@zfr) (@dc3 (@zB) (@zfn) (@zbf) (@zbf) (@dc5) (@dc0 (@zfm) (@zdo) (@zbf) (@zbx) (@dc2 (@zfl) (@zdq) (@zbf) (@zbf) (@dc0 (@zft (@zfy)) (@zz) (@zbf) (@zbx) (@zfz (@zfy) (@zbf) (@zbf) (@zfA) (@zfB (@zfx) (@zbx) (@zbf) (@zfC) (@dc0 (@zb (@zfK) (@zfN)) (@zI (@zgi) (@zfL)) (@zbf) (@zbf) (@dc0 (@zfK) (@zfN) (@zbf) (@zbf) (@zhK) (@dc0 (@zfM) (@zG) (@zbf) (@zbx) (@zbB (@zfL) (@zbx) (@zbf) (@zbC) (@zhL)) (@zbF))) (@dc2 (@zgi) (@zfL) (@zbf) (@zbf) (@dc0 (@zb (@zhP) (@zhS)) (@zI (@zib) (@zhQ)) (@zbf) (@zbf) (@dc0 (@zhP) (@zhS) (@zbx) (@zbf) (@zbF) (@dc0 (@zhR) (@zG) (@zbf) (@zbx) (@zbB (@zhQ) (@zbx) (@zbf) (@zbC) (@zie)) (@zbF))) (@dc2 (@zib) (@zhQ) (@zbf) (@zbf) (@dc0 (@zb (@zii) (@zik)) (@zdo) (@zbf) (@zbx) (@dc0 (@zii) (@zik) (@zbf) (@zbf) (@dc0 (@zft (@zim)) (@zz) (@zbf) (@zbx) (@zfz (@zim) (@zbf) (@zbf) (@zfA) (@zfB (@zil) (@zbx) (@zbf) (@zfC) (@zir (@zI (@zis) (@zio)) (@zbf) (@zbf) (@ziu) (@dc2 (@zis) (@zio) (@zbf) (@zbf) (@zdV (@zI (@ziv) (@zdS)) (@zbf) (@zbf) (@zef) (@dc2 (@ziv) (@zdS) (@zbf) (@zbf) (@dc0 (@zb (@ziJ) (@ziM)) (@zcd (@ziK)) (@zbf) (@zbf) (@dc0 (@ziJ) (@ziM) (@zbf) (@zbf) (@zkT) (@dc0 (@ziL) (@zG) (@zbf) (@zbx) (@zbB (@ziK) (@zbx) (@zbf) (@zbC) (@zkU)) (@zbF))) (@zcV (@ziK) (@zbf) (@zbf) (@zcG) (@zkU))) (@zee))) (@zit))))) (@zbC)) (@dc0 (@zft (@zkW)) (@zz) (@zbf) (@zbx) (@zfz (@zkW) (@zbf) (@zbf) (@zfA) (@zfB (@zkV) (@zbx) (@zbf) (@zfC) (@zir (@zI (@zfc) (@zio)) (@zbf) (@zbx) (@ziu) (@dc2 (@zfc) (@zio) (@zbx) (@zbf) (@zcx) (@zit))))) (@zbC))) (@zcx)) (@zie))) (@zhL))))) (@zbC)) (@dc0 (@zdp) (@zB) (@zbf) (@zbf) (@zeX) (@dc5))) (@zcx)))) (@dc1 (@zfp))) (@zfi))); let zkY := (@zbD (@zdA) (@zbf) (@zF) (@dc5) (@zkX)); (@dc0 (@zb (@zs) (@zH)) (@zI (@zbe) (@zD)) (@zbf) (@zF) (@dc0 (@zs) (@zH) (@zbf) (@zbf) (@zcW) (@dc0 (@zE) (@zG) (@zbf) (@zbx) (@zbB (@zD) (@zbx) (@zbf) (@zbC) (@zcX)) (@zbF))) (@dc2 (@zbe) (@zD) (@zF) (@zbf) (@dc0 (@zb (@zdA) (@zdD)) (@zI (@zdF) (@zdB)) (@zF) (@zF) (@dc0 (@zdA) (@zdD) (@zF) (@zF) (@zkX) (@dc0 (@zdC) (@zG) (@zF) (@zbx) (@zbB (@zdB) (@zbx) (@zF) (@zbC) (@zkY)) (@zbF))) (@dc2 (@zdF) (@zdB) (@zbf) (@zF) (@zkJ) (@zkY))) (@zcX))))))

/-- The physical transitions to flatten the supplied list of bit strings. -/
theorem cost_listJoinWords_cellBudget (xs : List (List Bool)) :
    listJoinWords.cost xs ≤ listJoinWords.bound.eval 1 * ((listCode id xs).length+1)^2 :=
  listJoinWords.cost_pow xs listJoinWords_degree_cellBudget

/-- The actual transitions on a given nested list are bounded in its own encoded length. -/
theorem cost_listFlatten_cellBudget {α : Type} (ea : α → List Bool) (d : α) (xss : List (List α)) :
    (listFlatten ea d).cost xss ≤ (listFlatten ea d).bound.eval 1 * ((listCode (listCode ea) xss).length+1)^5 :=
  (listFlatten ea d).cost_pow xss (listFlatten_degree ea d)

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  listJoinWords_degree_cellBudget
  cost_listJoinWords_cellBudget
  listFlatten_degree
  cost_listFlatten_cellBudget)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI

end

-- OAI.Computability.BorderVNP.CellTypedRecordSize
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

open ExactQuantumFactoring.BitStackProgram

/-- The raw scalar count of a profile header includes two list counts and eight
fields per route. -/
theorem record_profile_length (c : ℕ) (p : Port) (w : ℕ) (hs : List ℕ) (rs : List Route) :
    (record (.profile c p w hs rs)).length = 8 + hs.length + 8*rs.length := by
  have hr : (rs.flatMap route).length = 8*rs.length := by
    induction rs with
    | nil => rfl
    | cons r rs ih => simp [route,port] at ih ⊢; omega
  simp [record,port,vector,fieldList,hr]; omega

private theorem route_length_le (r : Route) {U : ℕ}
    (hr : r.term ≤ U ∧ r.lanes ≤ U ∧ Profile.PortBound U r.original ∧ Profile.PortBound U r.compact) :
    (Typed.route r).length ≤ 24*(U.size+1) := by
  have ht := Nat.size_le_size hr.1
  have hl := Nat.size_le_size hr.2.1
  have ho := port_length_le r.original hr.2.2.1
  have hc := port_length_le r.compact hr.2.2.2
  simp only [Typed.route,Typed.routeFields,prodCode,pairBits_length,Nat.size_eq_bits_len]
  omega

/-- One record in the CQF procedure encoding has length linear in its actual
number of transported scalars and the maximum binary field width. -/
theorem typed_record_length (r : Record) {U : ℕ} (hu : RecordFields r U) :
    (Typed.record r).length ≤ 64*(record r).length*(U.size+1) := by
  cases r with
  | zero c l p =>
    obtain ⟨⟨hc,hl,hp⟩,_⟩ := hu
    have := Nat.size_le_size hc; have := Nat.size_le_size hl; have := port_length_le p hp
    simp only [Typed.record,Typed.recordFields,sumCode,List.length_cons,prodCode,pairBits_length,Nat.size_eq_bits_len]
    change _ ≤ 64*6*(U.size+1); omega
  | equal c l p q =>
    obtain ⟨⟨hc,hl,hp,hq⟩,_⟩ := hu
    have := Nat.size_le_size hc; have := Nat.size_le_size hl; have := port_length_le p hp; have := port_length_le q hq
    simp only [Typed.record,Typed.recordFields,sumCode,List.length_cons,prodCode,pairBits_length,Nat.size_eq_bits_len]
    change _ ≤ 64*9*(U.size+1); omega
  | box i b c s =>
    obtain ⟨_,hi,hb,hc,hs⟩ := hu
    have := Nat.size_le_size hi; have := Nat.size_le_size hb; have := Nat.size_le_size hc; have := Nat.size_le_size hs
    simp only [Typed.record,Typed.recordFields,sumCode,List.length_cons,prodCode,pairBits_length,Nat.size_eq_bits_len]
    change _ ≤ 64*5*(U.size+1); omega
  | profile c p w hist rs =>
    obtain ⟨⟨hc,hw,_,_,hp,hr⟩,hh⟩ := hu
    have := Nat.size_le_size hc; have := Nat.size_le_size hw; have := port_length_le p hp
    have hx := list_length_le Nat.bits hist U.size (fun x h => by simpa only [Nat.size_eq_bits_len] using Nat.size_le_size (hh x h))
    have hz := list_length_le Typed.route rs (24*(U.size+1)) (fun r h => route_length_le r (hr r h))
    rw [record_profile_length]
    simp only [Typed.record,Typed.recordFields,Typed.naturals,sumCode,List.length_cons,prodCode,pairBits_length,Nat.size_eq_bits_len]
    nlinarith only [hx,hz,Nat.size_le_size hc,Nat.size_le_size hw,port_length_le p hp,
      Nat.zero_le (hist.length*U.size),Nat.zero_le (rs.length*U.size),Nat.zero_le U.size,Nat.zero_le hist.length,Nat.zero_le rs.length]

end CellSparse.Packet

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellEmitAddressCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram
open CellMacro.Generator (exprBits)
open RationalHitting.StackLanguage (codeWord)

variable {α : Type} {ea : α → List Bool} {a b : α → NatExpr} {n : α → ℕ}

/-- Every layout read by the native generator lies in this common maximum. -/
theorem meter_le_addrMeter (p : Address ea a) (x : α) {d : ℕ} (hd : d ≤ 8) :
    (p d).meter x ≤ addrMeter p x := by
  unfold addrMeter
  exact Finset.le_sup (f := fun k => (p k).meter x) (Finset.mem_range.mpr (by omega))

private theorem layout_le (e : NatExpr) {d : ℕ} (h : d ≤ 8) : (exprBits d e).length ≤ layoutSize e :=
  Finset.le_sup (f := fun k => (exprBits k e).length) (Finset.mem_range.mpr (by omega))

private theorem meter_litHead (p : Procedure ea Nat.bits n) (x : α) :
    (litAddr p 0).meter x ≤ 5000*p.meter x := by
  let raw : Word ea (fun z => (n z).bits) := p.result (fun _ => rfl)
  let tag := codeWord [false] ++ codeWord [false] ++ codeWord [false]
  have h := meter_wordPrepend tag (framed raw) x
  have hf := meter_framed raw x
  have hw := p.words_le_meter x
  have hraw : raw.meter x = p.meter x := Procedure.meter_result ..
  have ht : tag.length = 9 := rfl
  rw [ht] at h
  simp only [litAddr,OAI.Computability.BorderVNP.CellSparse.Packet.Emit.litHead,Procedure.meter_congrFun]
  change (wordPrepend tag (framed raw)).meter x ≤ _
  omega

/-- Even a padded dynamic literal is printed with only linear overhead in the
input-specific numeric procedure and the fixed padding word. -/
theorem meter_litAddr (p : Procedure ea Nat.bits n) (x : α) :
    addrMeter (litAddr p) x ≤ 10^19*(p.meter x+layoutSize (.lit 0)+1) := by
  apply Finset.sup_le
  intro d hd
  have h₀ := meter_litHead p x
  cases d with
  | zero => omega
  | succ d =>
    let pad := codeWord (exprBits d (.lit 0)) ++ exprBits d (.lit 0)
    have ha := meter_wordAppend (framed (litAddr p 0)) (constWord (ea:=ea) pad) x
    have hf := meter_framed (litAddr p 0) x
    have hc := meter_constWord ea pad x
    have hw := p.words_le_meter x
    have hl := layout_le (.lit 0) (d:=d) (by simp only [Finset.mem_range] at hd; omega)
    have hpad : pad.length = 3*(exprBits d (.lit 0)).length+1 := by
      simp only [pad,List.length_append,RationalHitting.StackLanguage.codeWord_length]; omega
    rw [hpad] at hc
    simp only [litAddr]
    change (wordAppend (framed (litAddr p 0)) (constWord (ea:=ea) pad)).meter x ≤ _
    omega

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellEmitStatementCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram
open CellMacro.Generator (serialized)

variable {α : Type} {ea : α → List Bool} {a b : α → NatExpr} {s t : α → Stmt}

/-- Printing a constant statement charges its actual sparse serialization. -/
theorem meter_constStmt (ea : α → List Bool) (s : Stmt) (x : α) :
    (constStmt ea s).meter x ≤ 3*((ea x).length+(serialized 8 s).length+1) :=
  meter_constWord ea _ x

/-- Sequential composition concatenates the actual two outputs. -/
theorem meter_seqStmt (p : Statement ea s) (q : Statement ea t) (x : α) :
    (seqStmt p q).meter x ≤ 10^12*(p.meter x+q.meter x) := by
  have he (z : α) : serialized 8 (s z) ++ serialized 8 (t z) = serialized 8 (.seq (s z) (t z)) := by
    simp [serialized,CellMacro.Generator.wire,records_append]
  change ((wordAppend p q).congrFun he).meter x ≤ _
  rw [Procedure.meter_congrFun (wordAppend p q) he x]
  exact meter_wordAppend p q x

/-- A dynamic loop prints its compact body just once. -/
theorem meter_loopStmt (p : Address ea a) (q : Statement ea s) (x : α) :
    (loopStmt p q).meter x ≤ 10^20*(addrMeter p x+q.meter x+1) := by
  let payload := wordAppend (framed (p 8)) q
  have h := meter_singleRecord (wordPrepend [true,false] payload) x
  have h₁ := meter_wordPrepend [true,false] payload x
  have h₂ := meter_wordAppend (framed (p 8)) q x
  have h₃ := meter_framed (p 8) x
  have h₄ := meter_le_addrMeter p x (d:=8) (by decide)
  change payload.meter x ≤ _ at h₂
  simp only [List.length_cons,List.length_nil] at h₁
  exact h.trans (by omega)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellVisitWidth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open RationalHitting

/-- Bounding a natural by a fixed polynomial costs only linearly many digits in the
binary width of its argument, with the actual leading coefficient and exponent accounted for. -/
theorem size_of_polynomial_field {x n C k : ℕ} (hx : x ≤ C*(n+2)^k) :
    x.size ≤ C.size + k*(n.size+1) := by
  have hb : n+2 ≤ 2^(n.size+1) := by
    have h := Nat.lt_size_self n
    have hp : 0 < 2^n.size := pow_pos (by decide) _
    rw [pow_succ]
    omega
  rw [Nat.size_le,pow_add,Nat.mul_comm k (n.size+1),pow_mul]
  exact hx.trans_lt ((Nat.mul_le_mul_left C (Nat.pow_le_pow_left hb k)).trans_lt
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self C) (pow_pos (pow_pos (by decide) _) _)))

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketInputSize
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

open CellMacro.Generator RationalHitting.StackLanguage

private theorem flatMap_le {α β : Type} (xs : List α) (f : α → List β) (w : α → ℕ) (C : ℕ)
    (h : ∀ x ∈ xs, (f x).length ≤ C*w x) : (xs.flatMap f).length ≤ C*(xs.map w).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (.tail _ hy))

private theorem record_length_le (r : Record) : (record r).length ≤ r.guardMassBound := by
  cases r with
  | zero c l p | equal c l p q | box id b c stride => simp [record,port,Record.guardMassBound]
  | profile c p w hist rs =>
    have hr := flatMap_le rs route (fun _ => 1) 8 (fun _ _ => le_rfl)
    simp only [List.map_const',List.sum_replicate_nat,Nat.mul_one] at hr
    simp only [record,Record.guardMassBound,port,vector,fieldList,List.length_cons,List.length_append,List.length_nil]
    nlinarith [Nat.zero_le (w*hist.length),Nat.zero_le (w*rs.length)]

private theorem boxes_words_le (bs : List (List Factor)) :
    (bs.flatMap (fieldList factor)).length ≤
      bs.length + 5*(bs.map fun fs => (fs.map Factor.staticMass).sum).sum := by
  induction bs with
  | nil => simp
  | cons fs bs ih =>
    have h := flatMap_le fs factor Factor.staticMass 5 (fun f _ => factor_length_le f)
    simp only [List.flatMap_cons,List.length_append,fieldList,List.length_cons,List.map_cons,List.sum_cons] at ⊢
    omega

private theorem reports_words (reports : List (List ℕ)) :
    (reports.flatMap vector).length = reports.length + (reports.map List.length).sum := by
  induction reports with
  | nil => rfl
  | cons bs r ih => simp [vector,ih]; omega

/-- Number of transported scalar fields; all emitted private factors and public rows
are charged directly to the input that contains them. -/
theorem words_length_le (D : Directory) (p : ℕ) : (words D p).length ≤
    5*storedMass D + D.recordMass + D.reportWidth + D.reportedCounts.length + 4 := by
  have hb := boxes_words_le D.boxes
  have hr := flatMap_le D.records record Record.guardMassBound 1 (fun r _ => by simpa using record_length_le r)
  simp only [Nat.one_mul] at hr
  simp only [words,fieldList,List.length_append,List.length_cons,List.length_nil,
    storedMass,Directory.recordMass,Directory.reportWidth,reports_words]
  omega

/-- Bounding all stored one-copy factors and the public rows bounds the number
of transported scalars quadratically in the local load scale. -/
theorem words_length_from_static (D : Directory) (p : ℕ) {A M : ℕ}
    (hstatic : D.StaticBounds A M) (hstore : storedMass D ≤ A*(M+1)^2) :
    (words D p).length ≤ (8*A+4)*(M+1)^2 := by
  let X := M+1
  have hX : 1 ≤ X := by dsimp [X]; omega
  have hX2 : X ≤ X^2 := by simpa [pow_two] using Nat.mul_le_mul_left X hX
  have hr := hstatic.records
  have hd := hstatic.digits
  have hl := hstatic.reports.trans (Nat.mul_le_mul_left A hX2)
  have hw : 5*storedMass D + D.recordMass + D.reportWidth + D.reportedCounts.length + 4 ≤
      (8*A+4)*X^2 := by
    change storedMass D ≤ A*X^2 at hstore
    change D.recordMass ≤ A*X^2 at hr
    change D.reportWidth ≤ A*X^2 at hd
    nlinarith only [hstore,hr,hd,hl,hX2,hX]
  exact (words_length_le D p).trans hw

end CellSparse.Packet

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellBoxMapMeter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {A B T I : Type} {ea : A → List Bool} {eb : B → List Bool}
variable {et : T → List Bool} {f : A → B → T}

/-- Mapping compact references costs at most one degree more than the indexed
lookup. The state that stores output prefixes is charged at their true word lengths. -/
theorem measured_listMapWith_cellBudget (d : B) (e : T)
    (p : Procedure (prodCode ea eb) et (fun y => f y.1 y.2))
    (arg : I → A × List B) (s : I → ℕ) {K H : ℕ}
    (hsize : ∀ i, (prodCode ea (listCode eb) (arg i)).length +
      (listCode et ((arg i).2.map (f (arg i).1))).length + 1 ≤ H*(s i+1))
    (hchild : ∀ i, ∀ b ∈ (arg i).2, p.cost ((arg i).1,b) ≤ K*(s i+1)^9) :
    Measured s 10 (listMapWith d e p) arg := by
  obtain ⟨Q,hQ⟩ := cost_listMapWith (ea:=ea) (eb:=eb) et d e
  let R := 3*(H+1)+(H+1)^2
  refine ⟨Q*(H+1)*(K+H^9+R^2+1)+H,fun i => ?_⟩
  let x := arg i
  let t := s i+1
  let a := (prodCode ea (listCode eb) x).length
  let z := (listCode et (x.2.map (f x.1))).length
  let n := x.2.length
  have ht : 1 ≤ t := Nat.succ_le_succ (Nat.zero_le _)
  have hs : a+z+1 ≤ H*t := hsize i
  have hn : n ≤ a := by
    have := list_length_le_code eb x.2
    simp only [n,a,prodCode,pairBits_length]
    omega
  have hz (b : B) (hb : b ∈ x.2) : (et (f x.1 b)).length ≤ z :=
    code_le_of_mem et (List.mem_map_of_mem hb)
  have hcost := hQ p x hz (hchild i)
  have hn' : n+1 ≤ (H+1)*t := by rw [Nat.add_mul,Nat.one_mul]; omega
  have hz' : z+1 ≤ (H+1)*t := by rw [Nat.add_mul,Nat.one_mul]; omega
  have h₁ : a+1 ≤ H*t := by omega
  have ha := Nat.pow_le_pow_left h₁ 9
  rw [Nat.mul_pow] at ha
  have h₂ : t ≤ t^2 := by simpa only [pow_one] using Nat.pow_le_pow_right ht (show 1 ≤ 2 by decide)
  have h₃ : (H+1)*t ≤ (H+1)*t^2 := Nat.mul_le_mul_left _ h₂
  have hprod := Nat.mul_le_mul hn' hz'
  rw [show ((H+1)*t)*((H+1)*t)=(H+1)^2*t^2 by ring] at hprod
  have hspan : tabSpan (prodCode ea (listCode eb)) n x z ≤ R*t^2 := by
    change a+n+(n+1)*(z+1)+1 ≤ (3*(H+1)+(H+1)^2)*t^2
    rw [Nat.add_mul (3*(H+1)) ((H+1)^2),Nat.mul_assoc 3 (H+1)]
    have hR : H*t ≤ (H+1)*t := Nat.mul_le_mul_right t (by omega)
    omega
  have hsp := Nat.pow_le_pow_left hspan 2
  rw [Nat.mul_pow,← pow_mul] at hsp
  have h₄ : t^(2*2) ≤ t^9 := Nat.pow_le_pow_right ht (by decide)
  have hsp' := hsp.trans (Nat.mul_le_mul_left _ h₄)
  have ht' : 1 ≤ t^9 := Nat.one_le_pow _ _ ht
  have hv : K*t^9+(a+1)^9+(tabSpan (prodCode ea (listCode eb)) n x z)^2+1 ≤
      (K+H^9+R^2+1)*t^9 := by
    simp only [Nat.add_mul,Nat.one_mul]
    omega
  have hfin := hcost.trans (Nat.mul_le_mul (Nat.mul_le_mul_left Q hn') hv)
  change _ ≤ Q*((H+1)*t)*((K+H^9+R^2+1)*t^9) at hfin
  rw [show Q*((H+1)*t)*((K+H^9+R^2+1)*t^9)=Q*(H+1)*(K+H^9+R^2+1)*t^10 by ring] at hfin
  change (listMapWith d e p).cost x+a+z+1 ≤ (Q*(H+1)*(K+H^9+R^2+1)+H)*t^10
  rw [Nat.add_mul]
  have ht₁ : t ≤ t^10 := by simpa only [pow_one] using Nat.pow_le_pow_right ht (show 1 ≤ 10 by decide)
  have hw := hs.trans (Nat.mul_le_mul_left H ht₁)
  omega

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  measured_listMapWith_cellBudget)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI

end

-- OAI.Computability.BorderVNP.CellEmitListCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram ExactQuantumFactoring.BitStackProgram.Procedure

variable {A B : Type} {ea : A → List Bool} {eb : B → List Bool}

private theorem flatten_meter {xs : List (List Bool)} {N S L : ℕ}
    (hn : xs.length = N) (hL : ∀ w ∈ xs, w.length ≤ L)
    (hs : (N+1)*(L+1)+1 ≤ S) :
    listJoinWords.meter xs ≤ 16*(listJoinWords.bound.eval 1+1)*S^2 := by
  have h := listCode_length_map_bound (id : List Bool → List Bool) id xs L hL
  simp only [id_eq,List.map_id_fun,hn] at h
  have hnle : N*(L+1) ≤ (N+1)*(L+1) := Nat.mul_le_mul_right _ (Nat.le_succ N)
  rw [show 2*L+2=2*(L+1) by ring,Nat.mul_left_comm N 2] at h
  have sq := Nat.pow_le_pow_left (by omega : (listCode id xs).length+1 ≤ 3*S) 2
  rw [Nat.mul_pow] at sq
  have cost := (cost_listJoinWords_cellBudget xs).trans (Nat.mul_le_mul_left _ sq)
  have hflat := flatten_length_le_code xs
  have ssq : S ≤ S^2 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ S) (show 1 ≤ 2 by decide)
  simp only [meter,id_eq]
  rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul]
  rw [show listJoinWords.bound.eval 1*(3^2*S^2) = 9*(listJoinWords.bound.eval 1*S^2) by ring] at cost
  omega

private theorem map_then_join {rows : A → List B} {words : A × List B → List (List Bool)}
    (hl : Procedure ea (listCode eb) rows) (p : Procedure (prodCode ea (listCode eb)) (listCode id) words)
    (x : A) {K C L : ℕ} (hnum : (words (x,rows x)).length = (rows x).length)
    (hout : ∀ w ∈ words (x,rows x), w.length ≤ L)
    (hcall : p.cost (x,rows x) ≤ K*((rows x).length+1)*(mapWork (ea := ea) (eb := eb) x (rows x) C L)) :
    (listJoinWords.comp (p.comp ((identity ea).pair hl))).meter x ≤
      (10^14*(K+1)*(listJoinWords.bound.eval 1+1))*
      (hl.meter x+((rows x).length+1)*(mapWork (ea := ea) (eb := eb) x (rows x) C L)) := by
  let env := (x,rows x)
  let N := (rows x).length
  let raw := (prodCode ea (listCode eb) env).length
  let S := tabSpan (prodCode ea (listCode eb)) N env L
  let V := mapWork (ea := ea) (eb := eb) x (rows x) C L
  let U := hl.meter x + (N+1)*V
  let J := listJoinWords.bound.eval 1+1
  let arg := (identity ea).pair hl
  let m := p.comp arg
  have hraw : raw+1 ≤ V := by
    have h : raw+1 ≤ (raw+1)^9 := Nat.le_self_pow (by decide) _
    change raw+1 ≤ C+(raw+1)^9+S^2+1
    omega
  have hsq : S^2 ≤ V := by change _ ≤ C+(raw+1)^9+S^2+1; omega
  have hnV : V ≤ (N+1)*V := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hu : (N+1)*V ≤ U := by dsimp [U]; omega
  have harg : (ea x).length+1 ≤ raw+1 := by
    simp only [raw,env,prodCode,pairBits_length]; omega
  have hK : 0 < K+1 := Nat.succ_pos K
  have hJ : 0 < J := Nat.succ_pos _
  have hkU : U ≤ (K+1)*J*U := Nat.le_mul_of_pos_left _ (Nat.mul_pos hK hJ)
  have hC : p.cost env ≤ (K+1)*J*U := by
    apply hcall.trans
    change K*(N+1)*V ≤ _
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul _ hu
    exact (Nat.le_succ K).trans (Nat.le_mul_of_pos_right _ hJ)
  have hlen := p.output_length_le_cost env
  have hp : p.meter env ≤ 4*((K+1)*J*U) := by
    change p.cost env+raw+(listCode id (words env)).length+1 ≤ _
    change _ ≤ raw+p.cost env at hlen
    omega
  have hs : (N+1)*(L+1)+1 ≤ S := by dsimp [S,tabSpan]; omega
  have hj := flatten_meter hnum hout hs
  change listJoinWords.meter (words env) ≤ 16*J*S^2 at hj
  have hjsq : J*S^2 ≤ (K+1)*J*U := by
    calc _ ≤ J*U := Nat.mul_le_mul_left _ (hsq.trans (hnV.trans hu))
         _ ≤ (K+1)*(J*U) := Nat.le_mul_of_pos_left _ hK
         _ = _ := (Nat.mul_assoc ..).symm
  have hid := meter_identity ea x
  have hi := meter_pair (identity ea) hl x
  have hm := meter_comp p arg x
  have hf := meter_comp listJoinWords m x
  change arg.meter x ≤ _ at hi
  change m.meter x ≤ 6*(arg.meter x+p.meter env) at hm
  change (listJoinWords.comp m).meter x ≤ 6*(m.meter x+listJoinWords.meter (words env)) at hf
  change (listJoinWords.comp m).meter x ≤ (10^14*(K+1)*J)*U
  have hhl : hl.meter x ≤ U := by dsimp [U]; omega
  rw [show (10^14*(K+1)*J)*U = 10^14*((K+1)*J*U) by ring]
  rw [Nat.mul_assoc] at hj
  omega

/-- The indexed compiler visits each stored record with its original ordinal.
Only the output length and clock at these specific child arguments are charged. -/
theorem meter_flatMapIdxList (ea : A → List Bool) (eb : B → List Bool) (d : B) :
    ∃ P : ℕ, ∀ {rows : A → List B} {f : A → ℕ → B → List Bool}
      (hl : Procedure ea (listCode eb) rows)
      (hf : Procedure (prodCode ea (prodCode Nat.bits eb)) id (fun z => f z.1 z.2.1 z.2.2))
      (x : A) {L C : ℕ},
      (∀ i : Fin (rows x).length, (f x i (rows x)[i]).length ≤ L) →
      (∀ i : Fin (rows x).length, hf.cost (x,i.val,(rows x)[i]) ≤ C) →
      (flatMapIdxList d hl hf).meter x ≤ P*(hl.meter x+((rows x).length+1)*
        (C+((prodCode ea (listCode eb) (x,rows x)).length+1)^9+
        (tabSpan (prodCode ea (listCode eb)) (rows x).length (x,rows x) L)^2+1)) := by
  obtain ⟨K,hK⟩ := cost_listMapIdxWith ea eb (id : List Bool → List Bool) d []
  refine ⟨10^14*(K+1)*(listJoinWords.bound.eval 1+1),?_⟩
  intro rows f hl hf x L C hL hC
  let p := listMapIdxWith d [] hf
  have h := hK hf (x,rows x) hL hC
  apply map_then_join (K := K) (C := C) (L := L) hl p x (List.length_mapIdx ..) _ h
  intro w hw
  have e := List.mem_iff_getElem.mp hw
  obtain ⟨i,hi,rfl⟩ := e
  have ht : i < (rows x).length := by simpa using hi
  rw [List.getElem_mapIdx]
  exact hL ⟨i,ht⟩

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellLocalFinish
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Finish

open ExactQuantumFactoring.BitStackProgram

/-- The word's encoded length is linear in the number of addresses times
their maximum binary length. -/
theorem code_length_le (x : Input) {W B : ℕ} (hw : x.2.2.2.length ≤ W)
    (hb : x.1.bits.length ≤ B) (ho : x.2.1.bits.length ≤ B) (hc : x.2.2.1.bits.length ≤ B)
    (hbits : ∀ i ∈ x.2.2.2, i.bits.length ≤ B) :
    (code x).length+1 ≤ 10*(W+1)*(B+1) := by
  have h := listCode_length_map_bound Nat.bits id x.2.2.2 B hbits
  simp only [List.map_id_fun,id_eq] at h
  have hm := Nat.mul_le_mul_right (2*B+2) hw
  simp only [code,prodCode,pairBits_length,Typed.naturals]
  rw [show 10*(W+1)*(B+1) = 10*(W*(B+1))+10*(B+1) by ring]
  rw [show 2*B+2 = 2*(B+1) by ring,Nat.mul_left_comm _ 2,Nat.mul_left_comm W 2] at hm
  rw [show 2*B+2 = 2*(B+1) by ring,Nat.mul_left_comm _ 2] at h
  omega

/-- Any polynomial bound on the number and binary lengths of one report's
fields yields a polynomial in that same logarithmic scale for the actual local
printer. The constants do not depend on the larger directory. -/
theorem printer_polylog (C j : ℕ) : ∃ A k : ℕ, ∀ (x : Input) (L : ℕ),
    x.2.2.2.length ≤ C*(L+1)^j → x.1.bits.length ≤ C*(L+1)^j →
    x.2.1.bits.length ≤ C*(L+1)^j → x.2.2.1.bits.length ≤ C*(L+1)^j →
    (∀ i ∈ x.2.2.2, i.bits.length ≤ C*(L+1)^j) → printer.meter x ≤ A*(L+1)^k := by
  let d := printer.bound.natDegree+1
  let A := 10*(C+1)^2
  refine ⟨(2*printer.bound.eval 1+2)*A^d, (2*j)*d, fun x L hw hb ho hc hs => ?_⟩
  let R := (L+1)^j
  have hR : 1 ≤ R := Nat.one_le_pow j _ (Nat.succ_pos _)
  have hlen := code_length_le x hw hb ho hc hs
  change _ ≤ 10*(C*R+1)*(C*R+1) at hlen
  have hbnd : C*R+1 ≤ (C+1)*R := by rw [Nat.add_mul,Nat.one_mul]; omega
  have hscale : (code x).length+1 ≤ A*(L+1)^(2*j) := by
    apply hlen.trans
    calc 10*(C*R+1)*(C*R+1) ≤ 10*((C+1)*R)*((C+1)*R) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hbnd) hbnd
         _ = A*(L+1)^(2*j) := by dsimp [A,R]; rw [two_mul,pow_add]; ring
  have h1 : (code x).length+1 ≤ ((code x).length+1)^d := Nat.le_self_pow (by dsimp [d]; omega) _
  have hcost := printer.cost_pow x (show printer.bound.natDegree ≤ d by dsimp [d]; omega)
  have hout := printer.output_length_le_cost x
  simp only [id_eq] at hout
  have htop : printer.meter x ≤ (2*printer.bound.eval 1+2)*((code x).length+1)^d := by
    rw [Nat.add_mul,Nat.mul_assoc]; simp only [Procedure.meter,id_eq]; omega
  apply htop.trans
  have hh := Nat.pow_le_pow_left hscale d
  rw [Nat.mul_pow,← Nat.pow_mul] at hh
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hh

/-- The outer invocation pays only the four source routines and the actual
clock of the fixed printer on the gathered fields. -/
theorem local_meter {A : Type} {ea : A → List Bool} {base off cap : A → ℕ} {bits : A → List ℕ}
    (hb : Procedure ea Nat.bits base) (ho : Procedure ea Nat.bits off)
    (hc : Procedure ea Nat.bits cap) (hs : Procedure ea Typed.naturals bits) (x : A) :
    (localStmt hb ho hc hs).meter x ≤ 10^32*(hb.meter x+ho.meter x+hc.meter x+hs.meter x+
      printer.meter (base x,off x,cap x,bits x)) := by
  have h₁ := Procedure.meter_pair hc hs x
  have h₂ := Procedure.meter_pair ho (hc.pair hs) x
  have h₃ := Procedure.meter_pair hb (ho.pair (hc.pair hs)) x
  apply (Procedure.meter_comp printer (hb.pair (ho.pair (hc.pair hs))) x).trans
  change 6*((hb.pair (ho.pair (hc.pair hs))).meter x+printer.meter (base x,off x,cap x,bits x)) ≤ _
  omega

end CellSparse.Packet.Emit.Finish

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellEmitSequenceCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram ExactQuantumFactoring.BitStackProgram.Procedure

/-- A sequence printer invokes its actual row printer once per stored row. Only the
compact printed word of each row is retained, before their final concatenation. -/
theorem meter_sequenceMapIdx {A B : Type} (ea : A → List Bool) (eb : B → List Bool) (d : B) :
    ∃ K : ℕ, ∀ {rows : A → List B} {f : A → ℕ → B → Stmt}
      (hl : Procedure ea (listCode eb) rows)
      (hf : Statement (prodCode ea (prodCode Nat.bits eb)) (fun z => f z.1 z.2.1 z.2.2))
      (x : A) {L C : ℕ},
      (∀ i : Fin (rows x).length, (CellMacro.Generator.serialized 8 (f x i (rows x)[i])).length ≤ L) →
      (∀ i : Fin (rows x).length, hf.cost (x,i.val,(rows x)[i]) ≤ C) →
      (sequenceMapIdx d hl hf).meter x ≤ K*(hl.meter x+((rows x).length+1)*
        (C+((prodCode ea (listCode eb) (x,rows x)).length+1)^9+
        (tabSpan (prodCode ea (listCode eb)) (rows x).length (x,rows x) L)^2+1)) := by
  obtain ⟨K,hK⟩ := meter_flatMapIdxList ea eb d
  refine ⟨K,?_⟩
  intro rows f hl hf x L C hL hC
  unfold sequenceMapIdx
  rw [meter_congrFun]
  exact hK (f:=fun x i b => CellMacro.Generator.serialized 8 (f x i b)) hl hf x hL hC

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellBoxResolutionMeter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

set_option maxRecDepth 35000
set_option maxHeartbeats 5000000

private theorem measured_oneWeight :
    Procedure.Measured (fun x => (prodCode emptyCode blockCode x).length) 9 OAI.Computability.BorderVNP.CellSparse.Packet.Emit.oneWeight id := by
  unfold OAI.Computability.BorderVNP.CellSparse.Packet.Emit.oneWeight
  apply Procedure.Measured.comp
  · exact Procedure.Measured.of_degree _ 9 (by decide) _ _ (by set_option maxRecDepth 40000 in set_option maxHeartbeats 6000000 in exact ((@Nat.le_trans _ 1 _ (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _))) (StackProcedure.DegreeCertificate.comp _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _))))) (by decide)))) (H := 1) (by simp)
  · apply Procedure.Measured.reparam measured_blockMultiplicity _ (H:=1)
    intro x
    simp only [prodCode,pairBits_length,id_eq,Nat.one_mul]
    omega

private theorem measured_weights : Procedure.Measured blockSpan 30 OAI.Computability.BorderVNP.CellSparse.Packet.Emit.weights id := by
  unfold OAI.Computability.BorderVNP.CellSparse.Packet.Emit.weights
  apply Procedure.Measured.comp
  · apply Procedure.Measured.pair
    · exact Procedure.Measured.of_degree _ 30 (by decide) _ _ (by set_option maxRecDepth 40000 in set_option maxHeartbeats 6000000 in exact ((@Nat.le_trans _ 1 _ (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (by decide)))) (H:=1)
        (by simp [blockSpan])
    · exact measured_getBlocks
  · obtain ⟨K,hK⟩ := measured_oneWeight
    apply Procedure.Measured.enlarge (e:=30) (d:=10) _ (by decide)
    apply Procedure.measured_listMapWith_cellBudget (H:=3) (K:=K*2^9)
    · intro D
      have h := weights_le D.blocks
      change (prodCode emptyCode (listCode blockCode) ((),D.blocks)).length+
          (Typed.naturals (D.blocks.map fun b => b.copies*b.factors.length)).length+1 ≤ _
      simp only [blockSpan,prodCode,pairBits_length,emptyCode,List.length_nil]
      omega
    · intro D b hb
      change b ∈ D.blocks at hb
      have := code_le_of_mem blockCode hb
      have hsize : (prodCode emptyCode blockCode ((),b)).length+1 ≤ 2*(blockSpan D+1) := by
        simp only [blockSpan,prodCode,pairBits_length,emptyCode,List.length_nil]
        omega
      exact ((Procedure.cost_le_meter OAI.Computability.BorderVNP.CellSparse.Packet.Emit.oneWeight ((),b)).trans (hK ((),b))).trans (by
        simpa only [Nat.mul_pow,Nat.mul_assoc] using Nat.mul_le_mul_left K (Nat.pow_le_pow_left hsize 9))

/-- The actual binary subtotal computation has a uniform operational bound, including
its compact source resolution and the computation of every original multiplicity. -/
theorem measured_getVisitCount : Procedure.Measured blockSpan 30 getVisitCount id := by
  unfold getVisitCount
  apply Procedure.Measured.comp _ _ _ measured_weights
  apply Procedure.Measured.enlarge (d:=9) _ (by decide)
  apply Procedure.Measured.reparam measured_sumBinary _ (H:=1)
  intro D
  have := weights_le D.blocks
  simp only [blockSpan,id_eq,Nat.one_mul]
  omega

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellLocalFactorLength
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

open ExactQuantumFactoring.BitStackProgram

private theorem naturals_width (xs : List ℕ) {U : ℕ} (h : ∀ x ∈ xs, x ≤ U) :
    (Typed.naturals xs).length ≤ xs.length*(2*U.size+2)+1 :=
  OAI.Computability.BorderVNP.CellSparse.Packet.list_length_le Nat.bits xs U.size fun x hx => by
    simpa only [Nat.size_eq_bits_len] using Nat.size_le_size (h x hx)

private theorem booleans_width (xs : List Bool) :
    (Typed.booleans xs).length ≤ xs.length*4+1 :=
  OAI.Computability.BorderVNP.CellSparse.Packet.list_length_le Procedure.boolCode xs 1 (fun _ _ => le_rfl)

/-- The typed encoding of a factor scales with its transported scalar count,
including every stored gadget ID. -/
theorem typed_factor_length (f : Factor) {U : ℕ} (hf : FactorFields f U) :
    (Typed.factor f).length ≤ 32*(factor f).length*(U.size+1) := by
  cases f with
  | truth ws rs | sign ws rs =>
    obtain ⟨⟨_,hw⟩,_⟩ := hf
    have w := naturals_width ws hw
    have r := booleans_width rs
    simp only [Typed.factor,Typed.factorFields,sumCode,List.length_cons,prodCode,pairBits_length,
      factor,vector,List.length_append,List.length_nil,List.length_map]
    nlinarith only [w,r,Nat.zero_le (ws.length*U.size),Nat.zero_le (rs.length*U.size),
      Nat.zero_le ws.length,Nat.zero_le rs.length,Nat.zero_le U.size]
  | gadget ws rs =>
    obtain ⟨⟨_,hw⟩,hr⟩ := hf
    have w := naturals_width ws hw
    have r := naturals_width rs hr
    simp only [Typed.factor,Typed.factorFields,sumCode,List.length_cons,prodCode,pairBits_length,
      factor,vector,List.length_append,List.length_nil]
    nlinarith only [w,r,Nat.zero_le (ws.length*U.size),Nat.zero_le (rs.length*U.size),
      Nat.zero_le ws.length,Nat.zero_le rs.length,Nat.zero_le U.size]
  | unary i p =>
    obtain ⟨⟨_,hi,hp⟩,_⟩ := hf
    have h := Nat.size_le_size hi
    have hp' := OAI.Computability.BorderVNP.CellSparse.Packet.port_length_le p hp
    simp only [Typed.factor,Typed.factorFields,sumCode,List.length_cons,prodCode,pairBits_length,
      Nat.size_eq_bits_len]
    change _ ≤ 32*5*(U.size+1)
    omega

/-- The same typed factor size charged to its one-copy table mass. -/
theorem typed_factor_length_of_mass (f : Factor) {U : ℕ} (hf : FactorFields f U) :
    (Typed.factor f).length ≤ 160*f.staticMass*(U.size+1) := by
  exact (typed_factor_length f hf).trans (by
    calc 32*(factor f).length*(U.size+1) ≤ 32*(5*f.staticMass)*(U.size+1) :=
           Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (OAI.Computability.BorderVNP.CellSparse.Packet.factor_length_le f))
         _ = _ := by ring)

namespace Emit.Local

end Emit.Local
end CellSparse.Packet

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellTypedDirectorySize
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

open ExactQuantumFactoring.BitStackProgram

private theorem list_charge {α : Type} (raw : α → List ℕ) (enc : α → List Bool) (xs : List α)
    {C W : ℕ} (hW : 0 < W) (hr : ∀ x ∈ xs, 0 < (raw x).length)
    (he : ∀ x ∈ xs, (enc x).length ≤ C*(raw x).length*W) :
    (listCode enc xs).length ≤ (2*C+2)*(fieldList raw xs).length*W := by
  induction xs with
  | nil =>
    change 1 ≤ (2*C+2)*1*W
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  | cons x xs ih =>
    have hx := he x List.mem_cons_self
    have hpos := hr x List.mem_cons_self
    have htail := ih (fun z hz => hr z (.tail _ hz)) (fun z hz => he z (.tail _ hz))
    have hlen : (fieldList raw (x::xs)).length = (raw x).length + (fieldList raw xs).length := by
      simp only [fieldList,List.flatMap_cons,List.length_cons,List.length_append,Nat.add_assoc]
    rw [listCode_length_cons,hlen,Nat.mul_add,Nat.add_mul]
    apply Nat.add_le_add _ htail
    calc 2*(enc x).length+2 ≤ 2*(C*(raw x).length*W)+2*((raw x).length*W) := by
           have h := Nat.mul_pos hpos hW
           omega
         _ = _ := by ring

private theorem typed_vector (bs : List ℕ) {U : ℕ} (h : ∀ i ∈ bs, i ≤ U) :
    (Typed.naturals bs).length ≤ 4*(vector bs).length*(U.size+1) := by
  have hh := list_charge (fun i : ℕ => [i]) Nat.bits bs (C := 1) (W := U.size+1)
    (by omega) (fun _ _ => by simp)
    (fun i hi => by simp only [List.length_singleton,Nat.size_eq_bits_len,Nat.one_mul]; have := Nat.size_le_size (h i hi); omega)
  have hv : fieldList (fun i : ℕ => [i]) bs = vector bs := by simp [fieldList,vector]
  simpa only [hv] using hh

/-- The complete typed CQF directory has length linear in its scalar count and largest
field width. Every stored factor is charged, including factors in unreferenced boxes. -/
theorem typed_directory_length (D : Directory) (p : ℕ) {U : ℕ} (h : RawFields D p U) :
    (Typed.directory D).length ≤ 300*(words D p).length*(U.size+1) := by
  let W := U.size+1
  have hW : 0 < W := by dsimp [W]; omega
  have hf (f : Factor) : 0 < (factor f).length := by cases f <;> simp [factor,port,vector]
  have hr (r : Record) : 0 < (record r).length := by cases r <;> simp [record,port,vector,fieldList]
  have hbox (fs : List Factor) (hm : fs ∈ D.boxes) :
      (listCode Typed.factor fs).length ≤ 66*(fieldList factor fs).length*W :=
    list_charge factor Typed.factor fs (C := 32) hW (fun f _ => hf f)
      (fun f hf' => typed_factor_length f ((h.boxes fs hm).2 f hf'))
  have hb := list_charge (fieldList factor) (listCode Typed.factor) D.boxes (C := 66) hW
    (fun fs _ => by simp [fieldList]) hbox
  have hrec := list_charge record Typed.record D.records (C := 64) hW (fun r _ => hr r)
    (fun r hm => typed_record_length r (h.records r hm))
  have hrep := list_charge vector Typed.naturals D.reportedCounts (C := 4) hW
    (fun bs _ => by simp [vector]) (fun bs hm => typed_vector bs ((h.reports bs hm).2))
  simp only [Typed.directory,prodCode,pairBits_length,words,List.length_append,List.length_singleton]
  change _ ≤ 300*(1+_+_+_)*W
  rw [show 300*(1+(fieldList (fieldList factor) D.boxes).length+(fieldList record D.records).length+
      (fieldList vector D.reportedCounts).length)*W =
      300*W+300*((fieldList (fieldList factor) D.boxes).length*W)+300*((fieldList record D.records).length*W)+
      300*((fieldList vector D.reportedCounts).length*W) by ring]
  rw [Nat.mul_assoc] at hb hrec hrep
  omega

end CellSparse.Packet

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellTypedBlockSize
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- Field widths of resolved references are inherited from the original public records
and the actual referenced private tables. A missing private table has no factors. -/
theorem resolved_fields (D : Directory) {p U : ℕ} (h : RawFields D p U) (b : BoxBlock)
    (hb : b ∈ D.blocks) : b.base ≤ U ∧ b.copies ≤ U ∧ b.stride ≤ U ∧
      ∀ f ∈ b.factors, FactorFields f U := by
  obtain ⟨r,hr,he⟩ := List.mem_filterMap.mp hb
  cases r with
  | zero | equal | profile => contradiction
  | box id base c stride =>
    change some (⟨base,c,stride,D.boxes.getD id []⟩ : BoxBlock) = some b at he
    obtain rfl := Option.some.inj he
    obtain ⟨_,_,hbase,hc,hs⟩ := h.records (.box id base c stride) hr
    refine ⟨hbase,hc,hs,?_⟩
    intro f hf
    by_cases hi : id < D.boxes.length
    · exact (h.boxes D.boxes[id] (List.getElem_mem hi)).2 f
        (by simpa only [List.getD,List.getElem?_eq_getElem hi,Option.getD_some] using hf)
    · simp only [List.getD,List.getElem?_eq_none (Nat.le_of_not_gt hi),Option.getD_none,List.not_mem_nil] at hf

private theorem factor_list_length (fs : List Factor) {U : ℕ}
    (h : ∀ f ∈ fs, FactorFields f U) :
    (listCode Typed.factor fs).length ≤ 2*(fs.length+factorMass fs)*(U.size+1)+1 := by
  induction fs with
  | nil => simp [listCode,factorMass]
  | cons f fs ih =>
    have hx := typed_factor_length_of_mass f (h f List.mem_cons_self)
    have hi := ih (fun x hx => h x (.tail _ hx))
    simp only [factorMass,List.map_cons,List.sum_cons,List.length_cons,listCode_length_cons] at hi ⊢
    nlinarith only [hx,hi,Nat.zero_le (f.staticMass*(U.size+1)),Nat.zero_le U.size]

private theorem block_entry_length (b : BoxBlock) {U : ℕ}
    (h : b.base ≤ U ∧ b.copies ≤ U ∧ b.stride ≤ U ∧ ∀ f ∈ b.factors, FactorFields f U) :
    2*(blockCode b).length+2 ≤
      8*(4+b.factors.length+factorMass b.factors)*(U.size+1) := by
  have hl := factor_list_length b.factors h.2.2.2
  have hb := Nat.size_le_size h.1
  have hc := Nat.size_le_size h.2.1
  have hs := Nat.size_le_size h.2.2.1
  simp only [blockCode,prodCode,pairBits_length,Nat.size_eq_bits_len]
  nlinarith only [hl,hb,hc,hs,Nat.zero_le (b.factors.length*(U.size+1)),
    Nat.zero_le (factorMass b.factors*(U.size+1)),Nat.zero_le U.size]

/-- Resolving repeated private references increases stored data only according to the
actual one-copy sweep mass and the widths of the original scalar fields. -/
theorem resolved_length_le (D : Directory) {p U : ℕ} (h : RawFields D p U) :
    (listCode blockCode D.blocks).length ≤ 8*D.boxMass*(U.size+1) := by
  have gen (bs : List BoxBlock) (hh : ∀ b ∈ bs, b ∈ D.blocks) :
      (listCode blockCode bs).length ≤
        8*((bs.map fun b => 4+b.factors.length+factorMass b.factors).sum+1)*(U.size+1) := by
    induction bs with
    | nil => simp [listCode]; omega
    | cons b bs ih =>
      have hi := ih (fun z hz => hh z (.tail _ hz))
      have hx := block_entry_length b (resolved_fields D h b (hh b List.mem_cons_self))
      simp only [listCode_length_cons,List.map_cons,List.sum_cons]
      nlinarith only [hi,hx]
  exact gen D.blocks (fun _ hx => hx)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSubtotalInputs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram CellMacro.Generator

private theorem piece_length {T : Type} (f : T → List Bool) (xs : List T) (x : T) (hx : x ∈ xs) :
    (f x).length ≤ (xs.flatMap f).length := by
  induction xs with
  | nil => simp at hx
  | cons t ts ih =>
    rw [List.flatMap_cons,List.length_append]
    rcases List.mem_cons.mp hx with rfl | hm
    · exact Nat.le_add_right ..
    · exact (ih hm).trans (Nat.le_add_left ..)

/-- The serialization of each report row is a contiguous component of the full
private directory serialization. Consequently a size bound on the whole directory
also bounds every true output retained during indexed report compilation. -/
theorem reportRow_output_length (D : Directory) (p : ℕ) (i : Fin D.reportedCounts.length) :
    (serialized 8 (Gadget.row D i D.reportedCounts[i])).length ≤ (serialized 8 (D.program p)).length := by
  have hr : Gadget.row D i D.reportedCounts[i] ∈ D.reportedCounts.zipIdx.map (fun z => Gadget.row D z.2 z.1) :=
    List.mem_map.mpr ⟨(D.reportedCounts[i],i.val),List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem i.isLt),rfl⟩
  have hs : (serialized 8 (Gadget.row D i D.reportedCounts[i])).length ≤ (serialized 8 D.subtotalGuards).length := by
    rw [Directory.subtotalGuards,serialized_sequence_list]
    exact piece_length _ _ _ hr
  apply hs.trans
  simp only [Directory.program,Directory.checkAssignment,Directory.countGuards,serialized,wire,records_append,List.length_append]
  omega

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellGadgetRowCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open CellMacro.Generator ExactQuantumFactoring.BitStackProgram
open ExactQuantumFactoring.BitStackProgram.Procedure

variable {A : Type} {ea : A → List Bool} {dir : A → Directory} {label : A → ℕ} {bits : A → List ℕ}

private theorem scoped_nat {a b c d e f g h m n u w : ℕ}
    (ha : a ≤ 10^19*(m+w+1)) (hb : b ≤ 3*(u+w+1)) (hc : c ≤ 3*(u+w+1))
    (hd : d ≤ 10^20*(a+b+1)) (he : e ≤ 10^20*(a+c+1))
    (hf : f ≤ 10^12*(n+e)) (hg : g ≤ 10^12*(d+f)) (hh : h = g) :
    h ≤ 10^70*(m+n+u+w+1) := by omega

/-- Scoping local flags has affine overhead in the actual scalar and statement
calls. Both fixed loop bodies are printed once, regardless of flag count. -/
theorem meter_scopedFlags {n : A → ℕ} {s : A → Stmt} (hn : Procedure ea Nat.bits n)
    (hs : Statement ea s) (x : A) :
    (scopedFlags hn hs).meter x ≤ 10^70*(hn.meter x+hs.meter x+(ea x).length+scopedGlue+1) := by
  let bound := litAddr hn
  let begin := constStmt ea (.fixed .guess)
  let finish := constStmt ea (.seq (.fixed (.literal false)) (.seq (.fixed .nand) (.fixed .guard)))
  let firstLoop := loopStmt bound begin
  let finalLoop := loopStmt bound finish
  let rest := seqStmt hs finalLoop
  apply scoped_nat (a := addrMeter bound x) (b := begin.meter x) (c := finish.meter x)
    (d := firstLoop.meter x) (e := finalLoop.meter x) (f := rest.meter x) (g := (seqStmt firstLoop rest).meter x)
  · apply (meter_litAddr hn x).trans
    apply Nat.mul_le_mul_left
    unfold scopedGlue; omega
  · apply (meter_constStmt ea _ x).trans
    apply Nat.mul_le_mul_left
    unfold scopedGlue; omega
  · apply (meter_constStmt ea _ x).trans
    apply Nat.mul_le_mul_left
    unfold scopedGlue; omega
  · exact meter_loopStmt ..
  · exact meter_loopStmt ..
  · exact meter_seqStmt ..
  · exact meter_seqStmt ..
  · rfl

private theorem row_nat {G R I S F A B C N W Z V K P T Q U Y H : ℕ}
    (hA : A ≤ 6*(N+G)) (hB : B ≤ 6*(A+R)) (hC : C ≤ 3*(Z+1))
    (hP : P ≤ 2*10^9*(B+V)) (hT : T ≤ 2*10^9*(A+P))
    (hQ : Q ≤ 2*10^9*(T+N)) (hU : U ≤ 6*(Q+S))
    (hY : Y ≤ 10^32*(C+B+A+K+F)) (hH : H ≤ 6*(A+I)) :
    10^70*(B+10^12*(H+10^12*(U+Y))+Z+W+1) ≤
      10^140*(N+V+K+Z+W+(G+R+I+S+F)+1) := by omega

/-- The actual full row printer has affine overhead in its genuine local
subcalls, with no polynomial evaluated on the ambient directory by the
constant-size scalar or local finish printers. -/
theorem gadgetRow_meter_le (hd : Procedure ea Typed.directory dir) (hi : Procedure ea Nat.bits label)
    (hs : Procedure ea Typed.naturals bits) (x : A) :
    (gadgetRowStmt hd hi hs).meter x ≤ 10^140*(hd.meter x+hi.meter x+hs.meter x+
      (ea x).length+scopedGlue+rowCharge (dir x) (label x) (bits x)+1) := by
  let D := dir x
  let c := D.visitCount
  let a := (c+1)*(c+1)
  let i := label x
  let bs := bits x
  let cp := getVisitCount.comp hd
  let ax := rectangle cp
  let zero := constant ea Nat.bits 0
  let ai := ax.pair hi
  let ps := cp.pair ai
  let args := ps.pair hd
  let sweep := Local.sweepStmt .gadget hd ps
  let term := Finish.localStmt zero ax cp hs
  let init := gadgetInit.comp cp
  let tail := seqStmt sweep term
  let check := seqStmt init tail
  have h₁ : cp.meter x ≤ 6*(hd.meter x+getVisitCount.meter D) := meter_comp ..
  have h₂ : ax.meter x ≤ 6*(cp.meter x+gadgetRectangle.meter c) := meter_comp ..
  have hz : zero.meter x ≤ 3*((ea x).length+1) := by
    simpa only [show (0 : ℕ).bits = [] by rfl,List.length_nil,Nat.add_zero] using meter_constant ea Nat.bits 0 x
  have hf : term.meter x ≤ 10^32*(zero.meter x+ax.meter x+cp.meter x+hs.meter x+
    Finish.printer.meter (0,a,c,bs)) := Finish.local_meter ..
  have hi' : init.meter x ≤ 6*(cp.meter x+gadgetInit.meter c) := meter_comp ..
  have hs' : sweep.meter x ≤ 6*(args.meter x+(Local.sweepPrinter .gadget).meter ((c,a,i),D)) :=
    meter_comp ..
  have htail := meter_seqStmt sweep term x
  have hcheck := meter_seqStmt init tail x
  have hscope := meter_scopedFlags ax check x
  apply hscope.trans
  have htail' : tail.meter x ≤ _ := htail
  have hcheck' : check.meter x ≤ 10^12*(init.meter x+10^12*(sweep.meter x+term.meter x)) :=
    hcheck.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left htail' _))
  apply (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left hcheck' _) _) _) _)).trans
  exact row_nat h₁ h₂ hz (meter_pair ax hi x) (meter_pair cp ai x) (meter_pair ps hd x) hs' hf hi'

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellLocalSweepFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

/-- A resolved box contains an original stored factor list, or the default empty list. -/
theorem resolved_factors_source (D : Directory) (b : BoxBlock) (hb : b ∈ D.blocks) :
    b.factors = [] ∨ b.factors ∈ D.boxes := by
  obtain ⟨r,_,he⟩ := List.mem_filterMap.mp hb
  cases r with
  | zero | equal | profile => contradiction
  | box id base c stride =>
    change some (⟨base,c,stride,D.boxes.getD id []⟩ : BoxBlock) = some b at he
    obtain rfl := Option.some.inj he
    by_cases hi : id < D.boxes.length
    · right
      simpa only [List.getD,List.getElem?_eq_getElem hi,Option.getD_some] using List.getElem_mem hi
    · left
      simp only [List.getD,List.getElem?_eq_none (Nat.le_of_not_gt hi),Option.getD_none]

/-- Every resolved one-copy list retains its bounded original count. -/
theorem resolved_factor_count (D : Directory) {p U : ℕ} (h : RawFields D p U) (b : BoxBlock)
    (hb : b ∈ D.blocks) : b.factors.length ≤ U := by
  rcases resolved_factors_source D b hb with he|hs
  · simp [he]
  · exact (h.boxes _ hs).1

/-- The cumulative start of any prefix uses at most the cube of the raw scalar bound. -/
theorem resolved_prefix_le (D : Directory) {p U : ℕ} (h : RawFields D p U) (i : ℕ) :
    ((D.blocks.take i).map fun b => b.copies*b.factors.length).sum ≤ U^3 := by
  have len : (D.blocks.take i).length ≤ U := calc
    _ ≤ D.blocks.length := by simp only [List.length_take]; exact min_le_right ..
    _ ≤ D.records.length := List.length_filterMap_le ..
    _ ≤ U := h.lengths.2.1
  have hsum := List.sum_le_sum (l := D.blocks.take i) (g := Function.const _ (U*U)) (fun b hb =>
    Nat.mul_le_mul (resolved_fields D h b (List.mem_of_mem_take hb)).2.1
      (resolved_factor_count D h b (List.mem_of_mem_take hb)))
  simp only [List.map_const,List.sum_replicate,nsmul_eq_mul] at hsum
  exact hsum.trans ((Nat.mul_le_mul_right (U*U) len).trans_eq (by ring))

namespace Local

end Local
end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellBoxSpanWidth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- The raw numerical maximum enters the block-span estimate only through its binary width. -/
theorem blockSpan_static_width (D : Directory) (p : ℕ) {A M U : ℕ} (hs : D.StaticBounds A M)
    (hstore : storedMass D ≤ A*(M+1)^2) (h : RawFields D p U) :
    blockSpan D ≤ (300*(8*A+4)+8*A)*(M+1)^2*(U.size+1) := by
  have hw := words_length_from_static D p hs hstore
  have hd := (typed_directory_length D p h).trans
    (Nat.mul_le_mul_right (U.size+1) (Nat.mul_le_mul_left 300 hw))
  have hm : M+1 ≤ (M+1)^2 := Nat.le_self_pow (by decide) _
  have hb := (resolved_length_le D h).trans
    (Nat.mul_le_mul_right (U.size+1) (Nat.mul_le_mul_left 8 (hs.boxes.trans (Nat.mul_le_mul_left A hm))))
  exact (Nat.add_le_add hd hb).trans_eq (by ring)

/-- An actual degree-`d` clock on box span gives degree `2*d` in local load and
degree `j*d` in any global width scale controlling the scalar fields. -/
theorem meter_width_of_blockSpan {β : Type} {eb : β → List Bool} {f : Directory → β}
    {d : ℕ} {prog : Procedure Typed.directory eb f} (hp : Procedure.Measured blockSpan d prog id)
    (A B j : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (D : Directory) (p M U L : ℕ), 0 < L →
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U.size+1 ≤ B*L^j →
      prog.meter D ≤ C*(M+1)^(2*d)*L^(j*d) := by
  obtain ⟨K,hK⟩ := hp
  let H := (300*(8*A+4)+8*A)*B
  refine ⟨(K+1)*(H+1)^d,by positivity,?_⟩
  intro D p M U L hL hs hstore h hu
  have hb := (blockSpan_static_width D p hs hstore h).trans (Nat.mul_le_mul_left _ hu)
  let S := (M+1)^2*L^j
  have hS : 0 < S := by dsimp [S]; positivity
  have hspan : blockSpan D+1 ≤ (H+1)*S := by
    have : (300*(8*A+4)+8*A)*(M+1)^2*(B*L^j) = H*S := by dsimp [H,S]; ring
    rw [this] at hb
    rw [Nat.add_mul,Nat.one_mul]; omega
  calc prog.meter D ≤ K*(blockSpan D+1)^d := hK D
       _ ≤ (K+1)*((H+1)*S)^d := Nat.mul_le_mul (Nat.le_succ K) (Nat.pow_le_pow_left hspan d)
       _ = _ := by simp only [S,Nat.mul_pow,← pow_mul,Nat.mul_assoc]

/-- The visit counter works with every width scale that bounds the stored binary IDs. -/
theorem getVisitCount_meter_static_width (A B j : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (D : Directory) (p M U L : ℕ), 0 < L →
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U.size+1 ≤ B*L^j →
      getVisitCount.meter D ≤ C*(M+1)^60*L^(j*30) :=
  meter_width_of_blockSpan measured_getVisitCount A B j

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellReportRowSource
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram ExactQuantumFactoring.BitStackProgram.Procedure

/-- The stored bit vector of an actual subtotal and its ordinal already fit in
the complete typed directory. -/
theorem report_argument_length (D : Directory) (i : Fin D.reportedCounts.length) :
    (prodCode Typed.directory (prodCode Nat.bits Typed.naturals) (D,i.val,D.reportedCounts[i])).length+1 ≤
      6*((Typed.directory D).length+1) := by
  let reports := listCode Typed.naturals D.reportedCounts
  have hi : i.val.bits.length ≤ i.val := by rw [Nat.size_eq_bits_len,Nat.size_le]; exact Nat.lt_two_pow_self
  have hn := list_length_le_code Typed.naturals D.reportedCounts
  have hb := code_le_of_mem Typed.naturals (List.getElem_mem (l := D.reportedCounts) i.isLt)
  have hh : reports.length ≤ (Typed.directory D).length := by
    simp only [reports,Typed.directory,prodCode,pairBits_length]
    omega
  change (Typed.naturals D.reportedCounts[i]).length ≤ reports.length at hb
  change _ ≤ reports.length at hn
  have ht := i.isLt
  simp only [prodCode,pairBits_length]
  omega

/-- Specialize the complete row printer to the directory, binary index, and
named wire list supplied by the native indexed report traversal. -/
theorem reportRow_meter_components (D : Directory) (i : Fin D.reportedCounts.length) :
    reportRow.meter (D,i.val,D.reportedCounts[i]) ≤ 10^149*((Typed.directory D).length+
      scopedGlue+rowCharge D i D.reportedCounts[i]+1) := by
  let enc := prodCode Nat.bits Typed.naturals
  let x := (D,i.val,D.reportedCounts[i])
  let env := first Typed.directory enc
  let rest := second Typed.directory enc
  let hd := (identity Typed.directory).comp env
  let hi := (first Nat.bits Typed.naturals).comp rest
  let hs := (second Nat.bits Typed.naturals).comp rest
  have hx := report_argument_length D i
  have he := meter_first Typed.directory enc x
  have hr := meter_second Typed.directory enc x
  have hdir := meter_comp (identity Typed.directory) env x
  have hid := meter_identity Typed.directory D
  have hidx := meter_comp (first Nat.bits Typed.naturals) rest x
  have hlist := meter_comp (second Nat.bits Typed.naturals) rest x
  have hf := meter_first Nat.bits Typed.naturals x.2
  have hsnd := meter_second Nat.bits Typed.naturals x.2
  have hpair : (enc x.2).length ≤ (prodCode Typed.directory enc x).length := by
    rw [prodCode,pairBits_length]; omega
  change env.meter x ≤ _ at he
  change rest.meter x ≤ _ at hr
  change hd.meter x ≤ 6*(env.meter x+(identity Typed.directory).meter D) at hdir
  change hi.meter x ≤ 6*(rest.meter x+(first Nat.bits Typed.naturals).meter x.2) at hidx
  change hs.meter x ≤ 6*(rest.meter x+(second Nat.bits Typed.naturals).meter x.2) at hlist
  change (prodCode Typed.directory enc x).length+1 ≤ _ at hx
  change (first Nat.bits Typed.naturals).meter x.2 ≤ 10*((enc x.2).length+1) at hf
  change (second Nat.bits Typed.naturals).meter x.2 ≤ 300*((enc x.2).length+1) at hsnd
  apply (gadgetRow_meter_le hd hi hs x).trans
  change 10^140*(hd.meter x+hi.meter x+hs.meter x+(prodCode Typed.directory enc x).length+scopedGlue+
    rowCharge D i D.reportedCounts[i]+1) ≤ _
  omega

/-- A bound on raw fields gives a polynomial bound on every scalar entering
the local report printer and its factor sweep. -/
theorem report_params_bound (D : Directory) (i : Fin D.reportedCounts.length) {p U B j n : ℕ}
    (hraw : RawFields D p U) (hU : U ≤ B*(n+2)^j) :
    Local.ParamsBound (D.visitCount,(D.visitCount+1)*(D.visitCount+1),i.val)
      ((B+2)^6*(n+2)^(6*j)) ∧ U ≤ (B+2)^6*(n+2)^(6*j) := by
  let Z := (n+2)^j
  have hZ : 1 ≤ Z := Nat.one_le_pow _ _ (by omega)
  have hbase : U+2 ≤ (B+2)*Z := by rw [Nat.add_mul]; change U ≤ B*Z at hU; omega
  have htop : (U+2)^6 ≤ (B+2)^6*(n+2)^(6*j) := by
    simpa only [Nat.mul_pow,Z,← Nat.pow_mul,Nat.mul_comm j 6] using Nat.pow_le_pow_left hbase 6
  have hvc := resolved_prefix_le D hraw D.blocks.length
  simp only [List.take_length] at hvc
  change D.visitCount ≤ U^3 at hvc
  have hplus : D.visitCount+1 ≤ (U+2)^3 := by
    apply (Nat.add_le_add_right hvc 1).trans
    nlinarith only [Nat.zero_le (U^2),Nat.zero_le U]
  have haux := Nat.pow_le_pow_left hplus 2
  rw [← pow_mul] at haux
  have hval : U ≤ (U+2)^6 := (show U ≤ U+2 by omega).trans (Nat.le_self_pow (by decide) _)
  have hv : D.visitCount ≤ (U+2)^6 := (Nat.le_succ _).trans (hplus.trans
    (Nat.pow_le_pow_right (by omega) (by decide)))
  have hi : i.val ≤ U := i.isLt.le.trans hraw.lengths.2.2
  exact ⟨⟨hv.trans htop,(by simpa only [pow_two] using haux.trans htop),hi.trans (hval.trans htop)⟩,
    hval.trans htop⟩

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellReportRowWidths
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open CellMacro.Generator ExactQuantumFactoring.BitStackProgram ExactQuantumFactoring.BitStackProgram.Procedure

/-- The prefix cap, its scratch rectangle and the binary gadget index have
at most a constant times the largest raw field's bit length. -/
theorem report_params_width (D : Directory) (i : Fin D.reportedCounts.length) {p U : ℕ}
    (raw : RawFields D p U) :
    Local.ParamsWidth (D.visitCount,(D.visitCount+1)*(D.visitCount+1),i.val) (17*(U.size+1)) := by
  obtain ⟨h,_⟩ := report_params_bound D i (B := 1) (j := 1) (n := U) raw (by simp)
  have small (x : ℕ) (hx : x ≤ 3^6*(U+2)^6) : x.size+1 ≤ 17*(U.size+1) := by
    have h := size_of_polynomial_field hx
    rw [show (3^6 : ℕ).size = 10 by decide] at h
    omega
  exact ⟨small _ h.1,small _ h.2.1,small _ h.2.2⟩

private theorem scalar_meter {T : Type} {enc : T → List Bool} {f : ℕ → T} (p : Procedure Nat.bits enc f) :
    ∃ C d : ℕ, ∀ n, p.meter n ≤ C*(n.size+1)^d := by
  let d := p.bound.natDegree+1
  obtain ⟨C,h⟩ := Measured.of_degree Nat.size d (Nat.succ_pos _) p id
    (Nat.le_succ _) (H := 1) (by intro n; simp [Nat.size_eq_bits_len])
  exact ⟨C,d,h⟩

/-- After the true visit count is computed, the scalar initialization and
rectangle computation each run on its canonical binary encoding. -/
theorem scalarRow_polylog (B j : ℕ) : ∃ C k : ℕ, ∀ cap L : ℕ, 0 < L →
    cap.size+1 ≤ B*L^j → gadgetRectangle.meter cap + gadgetInit.meter cap ≤ C*L^k := by
  obtain ⟨P,d,hp⟩ := scalar_meter gadgetRectangle
  obtain ⟨Q,e,hq⟩ := scalar_meter gadgetInit
  refine ⟨P*B^d+Q*B^e,j*(d+e),fun cap L hL hc => ?_⟩
  have grow (a i : ℕ) (h : a ≤ i) : L^(j*a) ≤ L^(j*i) :=
    Nat.pow_le_pow_right hL (Nat.mul_le_mul_left _ h)
  have h₁ := (hp cap).trans (Nat.mul_le_mul_left P (Nat.pow_le_pow_left hc d))
  have h₂ := (hq cap).trans (Nat.mul_le_mul_left Q (Nat.pow_le_pow_left hc e))
  rw [Nat.mul_pow,← pow_mul,← Nat.mul_assoc] at h₁ h₂
  rw [Nat.add_mul]
  exact Nat.add_le_add (h₁.trans (Nat.mul_le_mul_left _ (grow d (d+e) (by omega))))
    (h₂.trans (Nat.mul_le_mul_left _ (grow e (d+e) (by omega))))

/-- The localized terminal printer is polynomial in the global logarithmic
width, for every original report whose address count has that scale. -/
theorem terminalRow_polylog (B j R k : ℕ) : ∃ C e : ℕ, ∀ (D : Directory) (p U L : ℕ)
    (i : Fin D.reportedCounts.length), 0 < L → RawFields D p U → U.size+1 ≤ B*L^j →
    D.reportedCounts[i].length ≤ R*L^k →
    Finish.printer.meter (0,(D.visitCount+1)*(D.visitCount+1),D.visitCount,D.reportedCounts[i]) ≤ C*L^e := by
  obtain ⟨C,e,h⟩ := Finish.printer_polylog (17*B+R+1) (j+k)
  refine ⟨C,e,fun D p U L i hL raw hu hr => ?_⟩
  have plus : L-1+1 = L := by omega
  have hj := Nat.pow_le_pow_right hL (Nat.le_add_right j k)
  have hk := Nat.pow_le_pow_right hL (Nat.le_add_left k j)
  have hwidth := report_params_width D i raw
  have hnum : 17*(U.size+1) ≤ (17*B+R+1)*L^(j+k) := by
    calc _ ≤ 17*(B*L^j) := Nat.mul_le_mul_left _ hu
         _ = 17*B*L^j := (Nat.mul_assoc ..).symm
         _ ≤ _ := Nat.mul_le_mul (by omega) hj
  have he := h (0,(D.visitCount+1)*(D.visitCount+1),D.visitCount,D.reportedCounts[i]) (L-1)
  rw [plus] at he
  apply he
  · exact hr.trans (Nat.mul_le_mul (by omega) hk)
  · exact Nat.zero_le _
  · rw [Nat.size_eq_bits_len]; exact (Nat.le_succ _).trans (hwidth.2.1.trans hnum)
  · rw [Nat.size_eq_bits_len]; exact (Nat.le_succ _).trans (hwidth.1.trans hnum)
  · intro a ha
    have hu' := Nat.size_le_size ((raw.reports _ (List.getElem_mem i.isLt)).2 _ ha)
    rw [Nat.size_eq_bits_len]
    exact hu'.trans (by omega)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSubtotalEmitCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram CellMacro.Generator

private theorem reports_length (D : Directory) : (reportsCode D.reportedCounts).length ≤ (Typed.directory D).length := by
  simp only [Typed.directory,prodCode,pairBits_length,reportsCode]
  omega

private theorem reportSource_meter (D : Directory) :
    reportSource.meter D ≤ (reportSource.bound.eval 1+3)*((Typed.directory D).length+1) := by
  have h := reportSource.cost_pow D (d := 1) (by unfold reportSource; set_option maxRecDepth 40000 in set_option maxHeartbeats 6000000 in exact ((StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 0 1 (StackProcedure.DegreeCertificate.numeral _) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.numeral _))) (StackProcedure.DegreeCertificate.c _))) (StackProcedure.DegreeCertificate.comp _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _))) (StackProcedure.DegreeCertificate.comp _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _))))) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _))) (StackProcedure.DegreeCertificate.comp _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _))))))) (StackProcedure.DegreeCertificate.c _))) (StackProcedure.DegreeCertificate.comp _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _))) (StackProcedure.DegreeCertificate.comp _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _))))) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _))) (StackProcedure.DegreeCertificate.comp _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))))))) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.numeral _))))))
  have hr := reports_length D
  rw [pow_one] at h
  change reportSource.cost D + (Typed.directory D).length + (reportsCode D.reportedCounts).length+1 ≤ _
  rw [Nat.add_mul]; omega

set_option maxHeartbeats 2000000 in
/-- One additional factor of the local load pays for all reported IDs. The input,
output and report-count bounds come from the compact directory. The child meter
is evaluated only on reports that occur, including zero and empty counts. -/
theorem subtotalGuards_meter_of_rows (B e j : ℕ) (he : 18 ≤ e) :
    ∃ K : ℕ, ∀ (D : Directory) (p X L : ℕ), 1 ≤ X → 1 ≤ L →
      D.reportedCounts.length ≤ B*X → (Typed.directory D).length ≤ B*X^2*L^j →
      (serialized 8 (D.program p)).length ≤ B*X^2*L^j →
      (∀ i : Fin D.reportedCounts.length, reportRow.meter (D,i.val,D.reportedCounts[i]) ≤ B*X^e*L^j) →
      (subtotalGuardsStmt (Procedure.identity Typed.directory)).meter D ≤ K*X^(e+1)*L^(j*9) := by
  obtain ⟨Q,hQ⟩ := meter_sequenceMapIdx Typed.directory Typed.naturals []
  let A := B+1
  let G := reportSource.bound.eval 1+3
  let C := B+(4*A)^9+(8*A^2)^2+1
  refine ⟨Q*(G*A+A*C),?_⟩
  intro D p X L hX hL hn hd hp hr
  let Y := L^j
  let Z := X^e*Y^9
  let n := D.reportedCounts.length
  let raw := (prodCode Typed.directory reportsCode (D,D.reportedCounts)).length
  let words := B*X^2*Y
  let span := Procedure.tabSpan (prodCode Typed.directory reportsCode) n (D,D.reportedCounts) words
  have hA : 1 ≤ A := Nat.succ_pos _
  have hY : 1 ≤ Y := Nat.one_le_pow j L hL
  have hZ : 1 ≤ Z := Nat.mul_pos (Nat.one_le_pow _ _ hX) (Nat.one_le_pow _ _ hY)
  have hpow (k q : ℕ) (hk : k ≤ e) (hq : q ≤ 9) : X^k*Y^q ≤ Z :=
    Nat.mul_le_mul (Nat.pow_le_pow_right hX hk) (Nat.pow_le_pow_right hY hq)
  have hxy : 1 ≤ X^2*Y := Nat.mul_pos (Nat.one_le_pow _ _ hX) hY
  have hw : words+1 ≤ A*(X^2*Y) := by
    dsimp [words,A]
    rw [Nat.succ_mul,Nat.mul_assoc]
    omega
  have hnm : n+1 ≤ A*X := by
    change D.reportedCounts.length+1 ≤ (B+1)*X
    rw [Nat.succ_mul]; omega
  have hraw : raw+1 ≤ (4*A)*(X^2*Y) := by
    have hv := reports_length D
    change (Typed.directory D).length ≤ words at hd
    simp only [raw,prodCode,pairBits_length]
    rw [Nat.mul_assoc]
    omega
  have hspan : span ≤ (8*A^2)*(X^3*Y) := by
    have hpair := Nat.mul_le_mul hnm hw
    rw [show (A*X)*(A*(X^2*Y)) = A^2*(X^3*Y) by ring] at hpair
    have h₀ : A*(X^2*Y) ≤ A^2*(X^3*Y) := Nat.mul_le_mul (Nat.le_self_pow (by decide) _)
      (Nat.mul_le_mul_right Y (Nat.pow_le_pow_right hX (by decide)))
    have h₁ : A*X ≤ A^2*(X^3*Y) := by
      apply Nat.mul_le_mul (Nat.le_self_pow (by decide) _)
      exact (Nat.le_self_pow (by decide) X).trans (Nat.le_mul_of_pos_right _ hY)
    change raw+n+(n+1)*(words+1)+1 ≤ _
    rw [Nat.mul_assoc] at hraw ⊢
    omega
  have h₀ : B*X^e*Y ≤ B*Z := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by simpa using hpow e 1 le_rfl (by decide))
  have h₁ : (raw+1)^9 ≤ (4*A)^9*Z := by
    apply (Nat.pow_le_pow_left hraw 9).trans
    rw [Nat.mul_pow (4*A) (X^2*Y), Nat.mul_pow (X^2) Y,← Nat.pow_mul]
    exact Nat.mul_le_mul_left _ (hpow 18 9 he le_rfl)
  have h₂ : span^2 ≤ (8*A^2)^2*Z := by
    apply (Nat.pow_le_pow_left hspan 2).trans
    rw [Nat.mul_pow (8*A^2) (X^3*Y),Nat.mul_pow (X^3) Y,← Nat.pow_mul]
    exact Nat.mul_le_mul_left _ (hpow 6 2 (by omega) (by decide))
  have hbody : B*X^e*Y+(raw+1)^9+span^2+1 ≤ C*Z := by
    dsimp [C]; rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.one_mul]; omega
  have hout (i : Fin n) : (serialized 8 (Gadget.row D i D.reportedCounts[i])).length ≤ words :=
    (reportRow_output_length D p i).trans hp
  have hchild (i : Fin n) : reportRow.cost (D,i.val,D.reportedCounts[i]) ≤ B*X^e*Y :=
    (Procedure.cost_le_meter _ _).trans (hr i)
  have htotal := hQ (f := Gadget.row) reportSource reportRow D hout hchild
  change (subtotalGuardsStmt (Procedure.identity Typed.directory)).meter D ≤
    Q*(reportSource.meter D+(n+1)*(B*X^e*Y+(raw+1)^9+span^2+1)) at htotal
  have hprep := reportSource_meter D
  have hdir : (Typed.directory D).length+1 ≤ A*Z :=
    (Nat.add_le_add_right hd 1).trans (hw.trans (Nat.mul_le_mul_left _ (by simpa using hpow 2 1 (by omega) (by decide))))
  have hprep' := hprep.trans (Nat.mul_le_mul_left G hdir)
  have hpre : G*(A*Z) ≤ G*A*(X*Z) := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hX)
  have hrows := Nat.mul_le_mul hnm hbody
  rw [show (A*X)*(C*Z) = A*C*(X*Z) by ring] at hrows
  apply htotal.trans
  have hsum := Nat.add_le_add (hprep'.trans hpre) hrows
  rw [← Nat.add_mul] at hsum
  calc _ ≤ Q*((G*A+A*C)*(X*Z)) := Nat.mul_le_mul_left _ hsum
       _ = _ := by dsimp [Z,Y]; rw [Nat.pow_succ, Nat.pow_mul]; ring

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellReportRowScale
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open CellMacro.Generator ExactQuantumFactoring.BitStackProgram

/-- The true installed child of the native subtotal traversal has degree at most
62 in the local incidence load. The widths of the scalar identifiers and of each
announced subtotal enter only in a fixed polynomial in the separate bit scale. -/
theorem reportRow_meter_static_width (A T B j R k : ℕ) :
    ∃ C e : ℕ, 0 < C ∧ 0 < e ∧ ∀ (D : Directory) (p M U L : ℕ) (i : Fin D.reportedCounts.length),
      0 < L → D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U →
      U.size+1 ≤ B*L^j → (∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) →
      (∀ bs ∈ D.reportedCounts, bs.length ≤ R*L^k) →
      reportRow.meter (D,i.val,D.reportedCounts[i]) ≤ C*(M+1)^62*L^e := by
  obtain ⟨G,_,hg⟩ := getVisitCount_meter_static_width A B j
  obtain ⟨S,s,_,_,hs⟩ := Local.sweepPrinter_meter_static_width .gadget A T (17*B) j
  obtain ⟨Q,q,hq⟩ := scalarRow_polylog (17*B) j
  obtain ⟨F,t,hf⟩ := terminalRow_polylog B j R k
  let P := (300*(8*A+4)+8*A)*B
  let C := P+G+Q+S+F+scopedGlue+1
  let e := j+j*30+s+q+t+1
  refine ⟨10^149*C,e,Nat.mul_pos (by norm_num) (Nat.succ_pos _),Nat.succ_pos _,?_⟩
  intro D p M U L i hL st store raw hu tables width
  let X := M+1
  let bs := D.reportedCounts[i]
  let c := D.visitCount
  let aux := (c+1)*(c+1)
  let params : Local.Params := (c,aux,i.val)
  let Z := X^62*L^e
  have hx : 1 ≤ X := Nat.succ_pos M
  have grow (b a : ℕ) (hb : b ≤ 62) (ha : a ≤ e) : X^b*L^a ≤ Z :=
    Nat.mul_le_mul (Nat.pow_le_pow_right hx hb) (Nat.pow_le_pow_right hL ha)
  have pure (a : ℕ) (ha : a ≤ e) : L^a ≤ Z := by simpa only [pow_zero,one_mul] using grow 0 a (by decide) ha
  have one : 1 ≤ Z := by simpa only [pow_zero] using pure 0 (Nat.zero_le _)
  have hc := report_params_width D i raw
  have enlarge : 17*(U.size+1) ≤ (17*B)*L^j := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hu
  have hh : Local.ParamsWidth params ((17*B)*L^j) :=
    ⟨hc.1.trans enlarge,hc.2.1.trans enlarge,hc.2.2.trans enlarge⟩
  have hr : U.size+1 ≤ (17*B)*L^j := hu.trans (Nat.mul_le_mul_right _ (by omega))
  have heG := hg D p M U L hL st store raw hu
  have heS := hs params D p M U L hL st store raw hr hh tables
  have heQ := hq c L hL hh.1
  have heF := hf D p U L i hL raw hu (width _ (List.getElem_mem i.isLt))
  have heP : (Typed.directory D).length ≤ P*Z := by
    have hdir : (Typed.directory D).length ≤ blockSpan D := Nat.le_add_right ..
    apply hdir.trans ((blockSpan_static_width D p st store raw).trans ?_)
    calc (300*(8*A+4)+8*A)*(M+1)^2*(U.size+1) ≤ (300*(8*A+4)+8*A)*X^2*(B*L^j) := Nat.mul_le_mul_left _ hu
         _ = P*(X^2*L^j) := by dsimp only [P]; ring
         _ ≤ P*Z := Nat.mul_le_mul_left _ (grow 2 j (by decide) (by dsimp [e]; omega))
  have g : getVisitCount.meter D ≤ G*Z := heG.trans (by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (grow 60 (j*30) (by decide) (by dsimp [e]; omega)))
  have sw : (Local.sweepPrinter .gadget).meter (params,D) ≤ S*Z := heS.trans (by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (grow 62 s (by decide) (by dsimp [e]; omega)))
  have scalar : gadgetRectangle.meter c+gadgetInit.meter c ≤ Q*Z := heQ.trans
    (Nat.mul_le_mul_left _ (pure q (by dsimp [e]; omega)))
  have term : Finish.printer.meter (0,aux,c,bs) ≤ F*Z := heF.trans
    (Nat.mul_le_mul_left _ (pure t (by dsimp [e]; omega)))
  have glue : scopedGlue ≤ scopedGlue*Z := Nat.le_mul_of_pos_right _ one
  have charge : (Typed.directory D).length+scopedGlue+rowCharge D i bs+1 ≤ C*Z := by
    change (Typed.directory D).length+scopedGlue+
      (getVisitCount.meter D+gadgetRectangle.meter c+gadgetInit.meter c+
        (Local.sweepPrinter .gadget).meter (params,D)+Finish.printer.meter (0,aux,c,bs))+1 ≤ _
    dsimp only [C]; simp only [Nat.add_mul,Nat.one_mul]
    omega
  apply (reportRow_meter_components D i).trans
  rw [show (10^149*C)*(M+1)^62*L^e = 10^149*(C*Z) by dsimp [Z,X]; ring]
  exact Nat.mul_le_mul_left _ charge

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSubtotalPhysicalCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram CellMacro.Generator

private theorem collect_rows (A B j G g C e : ℕ) :
    ∃ K t : ℕ, 0 < K ∧ 0 < t ∧ ∀ (D : Directory) (p M E U V L : ℕ),
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → D.CompactFields p V →
      1 ≤ L → U.size+1 ≤ B*L^j → V.size+1 ≤ G*L^g →
      (∀ i : Fin D.reportedCounts.length, reportRow.meter (D,i.val,D.reportedCounts[i]) ≤ C*(M+1)^62*L^e) →
      (subtotalGuardsStmt (Procedure.identity Typed.directory)).meter D ≤ K*(M+E+1)^63*L^t := by
  let J := max (max j g) e + 1
  let Cin := 300*(8*A+4)*B
  let Cout := 16^4*64^9*directoryMassCoefficient A*((10000*3^3 : ℕ).size+6)*G
  let Q := A+Cin+Cout+C
  obtain ⟨K,hK⟩ := subtotalGuards_meter_of_rows Q 62 J (by decide)
  refine ⟨K+1,J*9,by omega,by dsimp [J]; omega,?_⟩
  intro D p M E U V L hs hm hr hc hL hU hV hrows
  let X := M+E+1
  have hM : M+1 ≤ X := by dsimp [X]; omega
  have hj : j ≤ J := by dsimp [J]; omega
  have hg : g ≤ J := by dsimp [J]; omega
  have he : e ≤ J := by dsimp [J]; omega
  have widen {b d t : ℕ} (hb : b ≤ Q) (ht : t ≤ J) :
      b*(M+1)^d*L^t ≤ Q*X^d*L^J :=
    Nat.mul_le_mul (Nat.mul_le_mul hb (Nat.pow_le_pow_left hM _)) (Nat.pow_le_pow_right hL ht)
  apply (hK D p X L (by omega) hL ?_ ?_ ?_ ?_).trans
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  · exact hs.reports.trans (Nat.mul_le_mul (by dsimp [Q]; omega) hM)
  · apply (typed_directory_length D p hr).trans
    have hp := words_length_from_static D p hs hm
    calc _ ≤ 300*((8*A+4)*(M+1)^2)*(B*L^j) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hp) hU
         _ = Cin*(M+1)^2*L^j := by dsimp [Cin]; ring
         _ ≤ _ := widen (by dsimp [Q]; omega) hj
  · exact (program_output_width D p hs hc hV).trans (widen (by change Cout ≤ Q; dsimp [Q]; omega) hg)
  · exact fun i => (hrows i).trans (widen (by dsimp [Q]; omega) he)

/-- The complete native subtotal pass has degree sixty-three in the local
load. The global identifiers and each individual report enter only through
their binary widths. The constants precede every directory and every order. -/
theorem reductionHelper7f439a4d0274 (A T B j G g R k : ℕ) :
    ∃ K t : ℕ, 0 < K ∧ 0 < t ∧ ∀ (D : Directory) (p M E U V L : ℕ),
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → D.CompactFields p V →
      1 ≤ L → U.size+1 ≤ B*L^j → V.size+1 ≤ G*L^g →
      (∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) → (∀ bs ∈ D.reportedCounts, bs.length ≤ R*L^k) →
      (subtotalGuardsStmt (Procedure.identity Typed.directory)).meter D ≤ K*(M+E+1)^63*L^t := by
  obtain ⟨C,e,_,_,hr⟩ := reportRow_meter_static_width A T B j R k
  obtain ⟨K,t,hK,ht,h⟩ := collect_rows A B j G g C e
  refine ⟨K,t,hK,ht,fun D p M E U V L hs hm raw hc hL hu hv tables digits =>
    h D p M E U V L hs hm raw hc hL hu hv (fun i => hr D p M U L i hL hs hm raw hu tables digits)⟩

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

section
set_option linter.all false
set_option autoImplicit false
open OAI
open OAI.Computability
open OAI.Computability.BorderVNP
open OAI.Computability.BorderVNP.CellSparse
open OAI.Computability.BorderVNP.CellSparse.Packet
open OAI.Computability.BorderVNP.CellSparse.Packet.Emit
open ExactQuantumFactoring.BitStackProgram CellMacro.Generator
theorem solution (A T B j G g R k : ℕ) :
    ∃ K t : ℕ, 0 < K ∧ 0 < t ∧ ∀ (D : Directory) (p M E U V L : ℕ),
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → D.CompactFields p V →
      1 ≤ L → U.size+1 ≤ B*L^j → V.size+1 ≤ G*L^g →
      (∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) → (∀ bs ∈ D.reportedCounts, bs.length ≤ R*L^k) →
      (subtotalGuardsStmt (Procedure.identity Typed.directory)).meter D ≤ K*(M+E+1)^63*L^t := by
  first
  | exact @OAI.Computability.BorderVNP.CellSparse.Packet.Emit.reductionHelper7f439a4d0274
  | apply OAI.Computability.BorderVNP.CellSparse.Packet.Emit.reductionHelper7f439a4d0274 <;> assumption
end
