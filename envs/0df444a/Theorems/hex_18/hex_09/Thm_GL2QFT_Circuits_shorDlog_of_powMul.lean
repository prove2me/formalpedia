-- Prove2me | Theorems.hex_18.hex_09.Thm_GL2QFT_Circuits_shorDlog_of_powMul
-- name    : GL2QFT.Circuits.shorDlog_of_powMul
-- status  : Proved
-- author  : @dmitry
-- created : 2026-11-29T18:20:54.882761+00:00
-- url     : https://prove2.me/theorems/1809690c-6da5-5aa1-b0a4-39054e2a58ca
-- title:
--   Uniform cyclic-group discrete logarithm via Shor reduction from a powMul oracle
-- statement:
--   Generic uniform quantum reduction computing $|x\rangle \mapsto |x, \mathrm{dlog}(x)\rangle$ over a cyclic group of known order $N(D)$ in $\mathrm{poly}(\log q, \log(1/\varepsilon))$ elementary gates using $\mathrm{QFT}_{N}$ and a uniform oracle for $(x, u, v) \mapsto g^u x^v$.
-- source:
--   Bruinsma, Posta, Stokvis, Grinko, Ozols (2026), Quantum Fourier transform toolbox, arXiv:2608.28573, Lemma 6.8

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves

open Classical
open GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity

namespace GL2QFT
namespace Circuits

theorem shorDlog_of_powMul
    {P : FieldData → Prop}
    {X : FieldData → Type} [∀ D, Fintype (X D)] [∀ D, DecidableEq (X D)]
    {mX : FieldData → ℕ} (cx : ∀ D, X D → Qubits (mX D))
    (N W : FieldData → ℕ) [∀ D, NeZero (N D)]
    (dlogMap : ∀ D, X D → ZMod (N D))
    (mulInv : ∀ D, ZMod (N D) → X D)
    (hInj : ∀ D, P D → Function.Injective (mulInv D))
    (hInv : ∀ D, P D → ∀ x : X D, mulInv D (dlogMap D x) = x)
    (hcx_inj : ∀ D, P D → Function.Injective (cx D))
    (hN : ∀ D, P D → 1 ≤ N D ∧ N D < 2 ^ W D)
    (hfN : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = LocalHamiltonian.encBin (N D))
    (hfW : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = encNat (W D))
    (hfmX : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = encNat (mX D))
    (hWbnd : ∃ c : ℕ, ∀ D, P D → W D ≤ c * (Nat.log 2 D.q + 2) ^ c)
    (hmXbnd : ∃ c : ℕ, ∀ D, P D → mX D ≤ c * (Nat.log 2 D.q + 2) ^ c)
    (hpow : UniformlyImplementsOn P
      (fun D => appendCode (cx D) (appendCode (zmodCode (W D) (N D)) (zmodCode (W D) (N D))))
      (fun D => appendCode (appendCode (cx D) (appendCode (zmodCode (W D) (N D)) (zmodCode (W D) (N D)))) (cx D))
      (fun D => permMat fun p : X D × (ZMod (N D) × ZMod (N D)) =>
        (p, mulInv D (p.2.1 + dlogMap D p.1 * p.2.2)))) :
    UniformlyImplementsOn P cx
      (fun D => appendCode (cx D) (zmodCode (W D) (N D)))
      (fun D => permMat fun x : X D => (x, dlogMap D x)) := by sorry

end Circuits
end GL2QFT
