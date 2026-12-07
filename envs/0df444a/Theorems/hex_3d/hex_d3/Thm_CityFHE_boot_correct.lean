-- Prove2me | Theorems.hex_3d.hex_d3.Thm_CityFHE_boot_correct
-- name    : CityFHE.boot_correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T23:24:32.394326+00:00
-- url     : https://prove2.me/theorems/3dd335b4-33ef-539f-a942-ba08d73ea134
-- title:
--   Bootstrapping correctness
-- statement:
--   Let $E$ be a homomorphic bit-encryption scheme whose decryption-circuit map is correct ($\mathsf{DecCircOK}$), and let $\kappa$ be key coins of the bootstrapped scheme $\mathsf{boot}(E)$ whose underlying key pair $(\mathsf{pk},\mathsf{sk})$ is bootstrappable ($\mathsf{EvalOK}$): $E$ correctly evaluates every augmented decryption circuit $\mathsf{augC}(c_1,c_2)$ on fresh encryptions.
--
--   Then for every $n$, every NAND formula $C$ on $n$ inputs, every $x\in\{0,1\}^n$ and all ciphertexts $c_1,\dots,c_n$ with $\mathsf{dec}(\mathsf{sk},c_i)=x_i$,
--   $$\mathsf{dec}\bigl(\mathsf{sk},\ \mathsf{bootEval}(\mathsf{pk}_{\mathsf{boot}},C,\vec c)\bigr)=C(x),$$
--   where $\mathsf{bootEval}$ evaluates each gate $\mathrm{NAND}(c,c')$ as $\mathsf{eval}(\mathsf{pk},\mathsf{augC}(c,c'),\mathrm{Enc}_{\mathsf{pk}}(\mathsf{sk}))$.
-- source:
--   C. Gentry, Fully Homomorphic Encryption Using Ideal Lattices, STOC 2009, https://doi.org/10.1145/1536414.1536440 (bootstrappable encryption); C. Gentry, A Fully Homomorphic Encryption Scheme, PhD thesis, Stanford 2009, https://crypto.stanford.edu/craig/craig-thesis.pdf (Chapter 4, bootstrappable encryption)

import Definitions.hex_8d.hex_13.Def_CityFHE

namespace CityFHE

/-- **Bootstrapping correctness.** If `decC` computes decryption and the key pair is
bootstrappable (`EvalOK`), then evaluating any NAND formula gate by gate in the bootstrapped
scheme decrypts to the formula's value on the plaintexts of its input ciphertexts. -/
theorem boot_correct (E : HE) (hD : DecCircOK E) (k : (boot E).KC) (hE : EvalOK E k.1)
    {n : ℕ} (C : Circ n) (c : Fin n → E.CT) (x : Fin n → Bool)
    (hc : ∀ i, E.dec (E.keygen k.1).2 (c i) = x i) :
    E.dec (E.keygen k.1).2 (bootEval E ((boot E).pk k) C c) = C.eval x := by sorry

end CityFHE
