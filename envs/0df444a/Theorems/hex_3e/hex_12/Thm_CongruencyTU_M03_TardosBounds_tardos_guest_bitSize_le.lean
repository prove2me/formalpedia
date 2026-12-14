-- Prove2me | Theorems.hex_3e.hex_12.Thm_CongruencyTU_M03_TardosBounds_tardos_guest_bitSize_le
-- name    : CongruencyTU.M03.TardosBounds.tardos_guest_bitSize_le
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-12-14T21:16:33.579723+00:00
-- url     : https://prove2.me/theorems/3e12a7b3-2958-563f-9fe0-75a2c68ffe7f
-- title:
--   SmallCertSpec guest bit size is polynomial in input length plus RHS bit size
-- statement:
--   There exists a fixed polynomial p (independent of the objective w) bounding the bit size of every Layer 1 rounded small-data LP guest input stdInput A' (h ∘ R) c by p(len(stdInput A h w) + bitSize(encVec h)).
-- source:
--   Auxiliary result for the Lean formalization of Lemma 25 in Nägele, Santiago and Zenklusen, Congruency-Constrained TU Problems Beyond the Bimodular Case, https://arxiv.org/abs/2109.03148v3. The implementation and its verification are original to this formalization.

import Mathlib
import Definitions.hex_3b.hex_0b.Def_CongruencyTU_Machine
import Definitions.hex_c8.hex_6a.Def_CongruencyTU_Instance
import Definitions.hex_ab.hex_1d.Def_CongruencyTU_M03RowMath
import Definitions.hex_e5.hex_1a.Def_CongruencyTU_M03ValueSpec

open Matrix Polynomial CongruencyTU CongruencyTU.M03
set_option autoImplicit false

theorem CongruencyTU.M03.TardosBounds.tardos_guest_bitSize_le :
    ∃ p : Polynomial ℕ, ∀ {r N k m : ℕ}
      {A : Matrix (Fin r) (Fin N) ℤ} {h : Fin r → ℤ} {w : Fin N → ℤ}
      {A' : Matrix (Fin k) (Fin m) ℤ} {R : Fin k → Fin r} {c : Fin m → ℤ},
      A'.IsTotallyUnimodular → Function.Injective R → m ≤ N →
      (∀ j : Fin m, |c j| ≤ ((k + 1) * (m + 1) : ℕ)) →
      bitSize (stdInput A' (h ∘ R) c) ≤
        p.eval ((stdInput A h w).length + bitSize (encVec h)) := by sorry
