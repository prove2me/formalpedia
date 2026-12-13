-- Prove2me | Theorems.hex_3d.hex_94.Thm_MindUploadOpen_CirculantNeuralEndomorphisms_remainder_two_count
-- name    : MindUploadOpen.CirculantNeuralEndomorphisms.remainder_two_count
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T22:17:48.410499+00:00
-- url     : https://prove2.me/theorems/3d941101-1d46-5ba0-b1ec-415fec4ffa2d
-- title:
--   Known result 5.24: circulant codes with remainder 2
-- statement:
--   For natural numbers n, p, d satisfying 2<p<n-1, with p and n coprime and n=pd+2, the number of neural-ring endomorphisms of the circulant code is 3n.
-- source:
--   Neha Gupta and Suhith K N, Neural Codes and Neural ring endomorphisms, arXiv:2106.06565v3, 20 September 2023, https://arxiv.org/html/2106.06565v3 . Proposition 5.24. This is a known result; no non-coprime case is included.

import Definitions.hex_e9.hex_79.Def_MOP_CirculantNeuralEndomorphisms

noncomputable section
open MindUploadOpen.CirculantNeuralEndomorphisms

theorem MindUploadOpen.CirculantNeuralEndomorphisms.remainder_two_count
    (n p d : ℕ) (hp : 2 < p) (hpn : p < n - 1)
    (hcoprime : Nat.Coprime p n) (hn : n = p * d + 2) :
    endomorphismCount n p = 3 * n := by
  sorry
