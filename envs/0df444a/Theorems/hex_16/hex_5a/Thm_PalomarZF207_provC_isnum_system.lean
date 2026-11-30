-- Prove2me | Theorems.hex_16.hex_5a.Thm_PalomarZF207_provC_isnum_system
-- name    : PalomarZF207.provC_isnum_system
-- status  : Proved
-- author  : @fl-39
-- created : 2026-11-30T02:27:51.132437+00:00
-- url     : https://prove2.me/theorems/165a224f-2748-5f67-829b-3a634437b85a
-- title:
--   Internal numeral predicate family $\mathrm{IsNum}_v(k)$ in Calculus $\mathcal{C}$
-- statement:
--   In any nonempty model $(V, E)$ of ZF, there exist internal numeral-code families $n_{11}, n_{12} : V \to V$ definable by a bounded ZF formula $f_P$ with parameters $p_s$ together with a parameterized family $\mathrm{IsNum}_v(k)$ for every variable label $v \ge 14$ and internal natural number $k \in \omega^V$, defined by
--   $$\mathrm{IsNum}_v(k) = \exists_{11}\bigl(D_{11} \land (n_{11}(k) \land \mathrm{Eq}_{11,v})\bigr),$$
--   which satisfies: (i) agreement with the standard $\chi$-translated numeral code $\chi([11,10], J_{\mathrm{trans}}(1, \mathrm{fNum}(m, 0)))$ on every standard numeral $m$; (ii) vacuity under the empty-marker hypothesis $C_{\mathrm{empty}}$ for every variable $w \ge 12$ with $w \ne v$; (iii) internal existence $\vdash_{\mathcal{C}} C_{\mathrm{empty}} \to \exists_v (D_v \land \mathrm{IsNum}_v(k))$; (iv) internal uniqueness $\vdash_{\mathcal{C}} \mathrm{IsNum}_v(k) \land \mathrm{IsNum}_w(k) \land D_v \land D_w \land C_{\mathrm{empty}} \to \mathrm{Eq}_{v,w}$ for distinct $v, w \ge 14$; (v) the zero property $\vdash_{\mathcal{C}} \mathrm{IsNum}_v(0^V) \land D_v \land C_{\mathrm{empty}} \to \chi([v,10], J_{\mathrm{trans}}(1, \mathrm{fEmpty}(0)))$; and (vi) the successor property $\vdash_{\mathcal{C}} \mathrm{IsNum}_u(k) \land \mathrm{IsNum}_v(k') \land D_u \land D_v \land C_{\mathrm{empty}} \to S_{u,v}$ whenever $k'$ is the internal successor of $k$ and $u, v \ge 14$ are distinct.
-- source:
--   J. Chang, Nonhalting and ZF-independence for a 207-state Turing machine (zf207.tex), Sections 5 & 8 (decomposition of PalomarZF207.provC_sigma1_complete)

import Definitions.hex_ad.hex_83.Def_palomar_zf207_history
import Definitions.hex_eb.hex_f3.Def_palomar_zf207_zf
import Definitions.hex_13.hex_74.Def_palomar_zf207_internal_prov
import Definitions.hex_25.hex_ed.Def_palomar_zf207_chi_gate

namespace PalomarZF207

theorem provC_isnum_system :
    ∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E →
      ∃ (n11 n12 : V → V) (isNum : Nat → V → V) (fP : Formula) (ps : Nat → V),
        Bound fP 11 ∧
        (∀ k, PalomarZF207History.NatObject E k →
          PalomarZF207History.NatObject E (n11 k) ∧ PalomarZF207History.NatObject E (n12 k)) ∧
        (∀ k r11 r12, PalomarZF207History.NatObject E k →
          (eval E fP (pushValue (pushValue (pushValue ps k) r11) r12) ↔
            PalomarZF207History.NatObject E r11 ∧ PalomarZF207History.NatObject E r12 ∧
            r11 = n11 k ∧ r12 = n12 k)) ∧
        (∀ m : Nat, ∀ km, PalomarZF207History.Numeral E m km →
          PalomarZF207History.Numeral E
            (PalomarZF207ChiGate.chi [11, 10] (PalomarZF207ChiGate.J_trans 1 (PalomarZF207ChiGate.fNum m 0)))
            (n11 km)) ∧
        (∀ v : Nat, 14 ≤ v → ∀ k, PalomarZF207History.NatObject E k →
          PalomarZF207History.NatObject E (isNum v k) ∧
          ∃ v11 d11 eq11v a1 a2 n2 u2,
            PalomarZF207History.Numeral E 11 v11 ∧
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [11, 10] (PalomarZF207ChiGate.fDomE 1 0)) d11 ∧
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [11, v, 10] (PalomarZF207ChiGate.fEqE 2 0 1)) eq11v ∧
            (∃ ne i1, PalomarZF207Internal.CalcNc E eq11v ne ∧ PalomarZF207Internal.CalcIc E (n11 k) ne i1 ∧ PalomarZF207Internal.CalcNc E i1 a1) ∧
            (∃ na1 i2, PalomarZF207Internal.CalcNc E a1 na1 ∧ PalomarZF207Internal.CalcIc E d11 na1 i2 ∧ PalomarZF207Internal.CalcNc E i2 a2) ∧
            PalomarZF207Internal.CalcNc E a2 n2 ∧ PalomarZF207Internal.CalcUc E v11 n2 u2 ∧
            PalomarZF207Internal.CalcNc E u2 (isNum v k)) ∧
        (∀ w v : Nat, 12 ≤ w → 14 ≤ v → w ≠ v → ∀ k, PalomarZF207History.NatObject E k →
          ∀ vw e0 u i r,
            PalomarZF207History.Numeral E w vw →
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [10] (PalomarZF207ChiGate.fEmpty 0)) e0 →
            PalomarZF207Internal.CalcUc E vw (isNum v k) u →
            PalomarZF207Internal.CalcIc E (isNum v k) u i →
            PalomarZF207Internal.CalcIc E e0 i r →
            PalomarZF207ChiGate.InternalProvC E r) ∧
        (∀ v : Nat, 14 ≤ v → ∀ k, PalomarZF207History.NatObject E k →
          ∀ vv dv e0 na i1 a n2 u2 ex r,
            PalomarZF207History.Numeral E v vv →
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [v, 10] (PalomarZF207ChiGate.fDomE 1 0)) dv →
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [10] (PalomarZF207ChiGate.fEmpty 0)) e0 →
            PalomarZF207Internal.CalcNc E (isNum v k) na →
            PalomarZF207Internal.CalcIc E dv na i1 →
            PalomarZF207Internal.CalcNc E i1 a →
            PalomarZF207Internal.CalcNc E a n2 →
            PalomarZF207Internal.CalcUc E vv n2 u2 →
            PalomarZF207Internal.CalcNc E u2 ex →
            PalomarZF207Internal.CalcIc E e0 ex r →
            PalomarZF207ChiGate.InternalProvC E r) ∧
        (∀ v w : Nat, 14 ≤ v → 14 ≤ w → v ≠ w → ∀ k, PalomarZF207History.NatObject E k →
          ∀ dv dw e0 eqvw i1 i2 i3 i4 r,
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [v, 10] (PalomarZF207ChiGate.fDomE 1 0)) dv →
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [w, 10] (PalomarZF207ChiGate.fDomE 1 0)) dw →
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [10] (PalomarZF207ChiGate.fEmpty 0)) e0 →
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [v, w, 10] (PalomarZF207ChiGate.fEqE 2 0 1)) eqvw →
            PalomarZF207Internal.CalcIc E e0 eqvw i1 →
            PalomarZF207Internal.CalcIc E dw i1 i2 →
            PalomarZF207Internal.CalcIc E dv i2 i3 →
            PalomarZF207Internal.CalcIc E (isNum w k) i3 i4 →
            PalomarZF207Internal.CalcIc E (isNum v k) i4 r →
            PalomarZF207ChiGate.InternalProvC E r) ∧
        (∀ v : Nat, 14 ≤ v → ∀ z, PalomarZF207History.Empty E z →
          ∀ dv e0 fz i1 i2 r,
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [v, 10] (PalomarZF207ChiGate.fDomE 1 0)) dv →
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [10] (PalomarZF207ChiGate.fEmpty 0)) e0 →
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [v, 10] (PalomarZF207ChiGate.J_trans 1 (PalomarZF207ChiGate.fEmpty 0))) fz →
            PalomarZF207Internal.CalcIc E e0 fz i1 →
            PalomarZF207Internal.CalcIc E dv i1 i2 →
            PalomarZF207Internal.CalcIc E (isNum v z) i2 r →
            PalomarZF207ChiGate.InternalProvC E r) ∧
        (∀ u v : Nat, 14 ≤ u → 14 ≤ v → u ≠ v → ∀ k k',
          PalomarZF207History.NatObject E k → PalomarZF207History.Succ E k k' →
          ∀ du dv e0 suv i1 i2 i3 i4 r,
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [u, 10] (PalomarZF207ChiGate.fDomE 1 0)) du →
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [v, 10] (PalomarZF207ChiGate.fDomE 1 0)) dv →
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [10] (PalomarZF207ChiGate.fEmpty 0)) e0 →
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [u, v, 10] (PalomarZF207ChiGate.J_trans 2 (PalomarZF207ChiGate.fSucc 0 1))) suv →
            PalomarZF207Internal.CalcIc E e0 suv i1 →
            PalomarZF207Internal.CalcIc E dv i1 i2 →
            PalomarZF207Internal.CalcIc E du i2 i3 →
            PalomarZF207Internal.CalcIc E (isNum v k') i3 i4 →
            PalomarZF207Internal.CalcIc E (isNum u k) i4 r →
            PalomarZF207ChiGate.InternalProvC E r) := by sorry

end PalomarZF207
