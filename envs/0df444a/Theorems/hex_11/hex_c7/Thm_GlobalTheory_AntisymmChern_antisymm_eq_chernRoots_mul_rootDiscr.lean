-- Prove2me | Theorems.hex_11.hex_c7.Thm_GlobalTheory_AntisymmChern_antisymm_eq_chernRoots_mul_rootDiscr
-- name    : GlobalTheory.AntisymmChern.antisymm_eq_chernRoots_mul_rootDiscr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T17:43:58.819092+00:00
-- url     : https://prove2.me/theorems/11c7e29d-02d9-577d-b993-69b80c1dd8bd
-- title:
--   Antisymm Chern: antisymm eq chern Roots mul root Discr
-- statement:
--   The Antisymm Chern construction uses the antisymm eq chern Roots mul root Discr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AntisymmEqChernRootsMulRootDiscr.lean#L14-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AntisymmEqChernRootsMulRootDiscr.lean#L14-L26

import Mathlib
import Definitions.hex_5a.hex_af.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordProportionality_1c657ce3df292e7e
import Definitions.hex_3d.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeylAntisymmetrizationRenameBlockPermSignStatement
import Definitions.hex_ad.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeylAntisymmetrizationRenameSwapNegStatement
import Definitions.hex_30.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRelativeTangentTopChernRenameBlockPermStatement
import Definitions.hex_02.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRelativeTangentTopChernNeZeroStatement
import Definitions.hex_8a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_XSubXDvdOfRenameSwapEqNegStatement
import Definitions.hex_4b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRelativeTangentTopChernDvdOfDifferencesDvdStatement
import Definitions.hex_ef.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricPolyChernRootsStatement
import Definitions.hex_8a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AntisymmEqChernRootsMulRootDiscr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric
open GlobalTheory GlobalTheory.AntisymmChern

theorem GlobalTheory.AntisymmChern.antisymm_eq_chernRoots_mul_rootDiscr : ∀ (ι : Type) [Fintype ι] (m : ι → ℕ) (Q : MvPolynomial (Root m) ℝ), ∃ R : MvPolynomial (ι × ℕ) ℝ, antisymm Q = chernRoots m R * rootDiscr m := by sorry
