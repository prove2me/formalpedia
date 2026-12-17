-- Prove2me | Theorems.hex_1e.hex_9f.Thm_GlobalTheory_GoodMetric_FibreAntisymm_antisymm_chernRoots_mul
-- name    : GlobalTheory.GoodMetric.FibreAntisymm.antisymm_chernRoots_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:00:23.084281+00:00
-- url     : https://prove2.me/theorems/1e9fc95b-b75b-51c9-845e-f05a55bb79a1
-- title:
--   Fibre Antisymm: antisymm chern Roots mul
-- statement:
--   The Fibre Antisymm construction uses the antisymm chern Roots mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AntisymmChernRootsMulFibrePoint.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AntisymmChernRootsMulFibrePoint.lean#L22-L27

import Mathlib
import Definitions.hex_a2.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchubGamApply
import Definitions.hex_9a.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRelativeTangentTopChernRenameBlockPerm
import Definitions.hex_17.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AntisymmChernRootsMulFibrePoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Classical
open GlobalTheory GlobalTheory.GoodMetric GlobalTheory.GoodMetric.FibreAntisymm
open GlobalTheory.GoodMetric

theorem GlobalTheory.GoodMetric.FibreAntisymm.antisymm_chernRoots_mul (ι : Type) [Fintype ι] (m : ι → ℕ) (R : MvPolynomial (ι × ℕ) ℝ)
    (Q : MvPolynomial (Root m) ℝ) : antisymm (chernRoots m R * Q) = chernRoots m R * antisymm Q := by sorry
