-- Prove2me | Theorems.hex_16.hex_56.Thm_GL2QFT_Circuits_shorDlog_cleanCompile_printer
-- name    : GL2QFT.Circuits.shorDlog_cleanCompile_printer
-- status  : Proved
-- author  : @marozols
-- created : 2026-12-02T22:18:45.700623+00:00
-- url     : https://prove2.me/theorems/165663b8-63d9-5102-8475-18c12c70ec55
-- title:
--   Uniform printer and size bound for the compute–copy–uncompute circuit
-- statement:
--   Uniform printing and polynomial size of the compute–copy–uncompute circuit `ShorCleanCompile.cleanCircuit (mX D) (W D) (c D k)`. Suppose the register widths $m_X(D)$ and $W(D)$ are printed in unary from the field data by polynomial-time functions and are bounded by a polynomial in $\log q$, the work circuits $c(D,k)$ on $w(D,k)\ge \max(m_X(D),W(D))$ wires are printed from $D$ and $1^k$ by a polynomial-time function, and their sizes are polynomial in $\log q+k$. Then one polynomial-time function prints, from the code of $D$ followed by $1^k$, the wire count $m_X(D)+W(D)+w(D,k)$ in unary followed by the instruction list of the assembled circuit, and the assembled circuit has size at most $a(\lfloor\log_2 q\rfloor+k+2)^a$ for one constant $a$.
-- source:
--   Printing half of the reduction of GL2QFT.Circuits.shorDlog_cleanRecovery_compile (coherent amplified Shor reduction; C. Bruinsma, P. M. Posta, J. Stokvis, D. Grinko and M. Ozols, Quantum Fourier transform toolbox, https://arxiv.org/abs/2608.28573v2, Section 6.4.1). The statement is an intermediate circuit stage (uniformity of Bennett's compute-copy-uncompute), not a statement of the paper.

import Definitions.hex_af.hex_06.Def_GL2QFT_Circuits_ShorCleanCompile
set_option autoImplicit false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity

theorem GL2QFT.Circuits.shorDlog_cleanCompile_printer
    {P : FieldData→Prop} {mX W : FieldData→ℕ}
    (hfW : ∃ f : Str→Str,PolyTimeComputable f ∧ ∀ D,P D→f D.encData=encNat (W D))
    (hfmX : ∃ f : Str→Str,PolyTimeComputable f ∧ ∀ D,P D→f D.encData=encNat (mX D))
    (hWbnd : ∃ c : ℕ,∀ D,P D→W D ≤ c*(Nat.log 2 D.q+2)^c)
    (hmXbnd : ∃ c : ℕ,∀ D,P D→mX D ≤ c*(Nat.log 2 D.q+2)^c)
    (w : FieldData→ℕ→ℕ) (c : ∀ D k,List (Instr (w D k)))
    (hw : ∀ D,P D→∀ k,mX D ≤ w D k ∧ W D ≤ w D k)
    (hf : ∃ f : Str→Str,PolyTimeComputable f ∧ ∀ D,P D→∀ k,
      f (D.encData++encNat k)=encNat (w D k)++encLayer (c D k))
    (hlen : ∃ a : ℕ,∀ D,P D→∀ k,(c D k).length ≤ a*(Nat.log 2 D.q+k+2)^a) :
    ∃ (f : Str→Str) (a : ℕ),
      PolyTimeComputable f ∧
      (∀ D,P D→∀ k,f (D.encData++encNat k)=
        encNat (mX D+(W D+w D k))++encLayer (ShorCleanCompile.cleanCircuit (mX D) (W D) (c D k))) ∧
      (∀ D,P D→∀ k,(ShorCleanCompile.cleanCircuit (mX D) (W D) (c D k)).length ≤
        a*(Nat.log 2 D.q+k+2)^a) := by sorry
