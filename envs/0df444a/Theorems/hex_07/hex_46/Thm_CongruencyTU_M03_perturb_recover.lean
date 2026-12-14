-- Prove2me | Theorems.hex_07.hex_46.Thm_CongruencyTU_M03_perturb_recover
-- name    : CongruencyTU.M03.perturb_recover
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-12-14T02:35:50.460083+00:00
-- url     : https://prove2.me/theorems/0746ea9b-2577-5caa-9a9b-f4fc9344c864
-- title:
--   Recovering a TU integer minimizer from optimal values via powers-of-two perturbation
-- statement:
--   For a totally unimodular inequality system Hx ≤ d and an oracle F returning optimal integer values for all linear objectives, the perturbed cost a = rowPerturb(c) isolates a unique c-minimizer x whose j-th coordinate equals F(a + eⱼ) − F(a).
-- source:
--   Auxiliary result for the Lean formalization of Lemma 25 in Nägele, Santiago and Zenklusen, Congruency-Constrained TU Problems Beyond the Bimodular Case, https://arxiv.org/abs/2109.03148v3. The implementation and its verification are original to this formalization.

import Mathlib
import Definitions.hex_3b.hex_0b.Def_CongruencyTU_Machine
import Definitions.hex_c8.hex_6a.Def_CongruencyTU_Instance
import Definitions.hex_ab.hex_1d.Def_CongruencyTU_M03RowMath

open Matrix CongruencyTU CongruencyTU.M03

theorem CongruencyTU.M03.perturb_recover (m n : ℕ) (H : Matrix (Fin m) (Fin n) ℤ)
    (d : Fin m → ℤ) (c : Fin n → ℤ) (F : (Fin n → ℤ) → ℤ)
    (hTU : H.IsTotallyUnimodular)
    (hF : ∀ u, ∃ x, IsIntMin H d u x ∧ F u = u ⬝ᵥ x) :
    ∃ x, IsIntMin H d c x ∧
      ∀ j : Fin n, x j = F (rowPerturb c + Pi.single j 1) - F (rowPerturb c) := by sorry
