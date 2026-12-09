-- Prove2me | Theorems.hex_36.hex_50.Thm_GlobalTheory_GoodMetric_antisymm_rename_sigmaCongrRight
-- name    : GlobalTheory.GoodMetric.antisymm_rename_sigmaCongrRight
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T17:41:48.505691+00:00
-- url     : https://prove2.me/theorems/36501781-39ca-5d91-beaa-62e921cdd94b
-- title:
--   Good Metric: antisymm rename sigma Congr Right
-- statement:
--   The Good Metric construction uses the antisymm rename sigma Congr Right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeylAntisymmetrizationRenameBlockPermSign.lean#L7-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeylAntisymmetrizationRenameBlockPermSign.lean#L7-L26

import Mathlib
import Definitions.hex_5a.hex_af.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordProportionality_1c657ce3df292e7e
import Definitions.hex_27.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeylAntisymmetrizationRenameBlockPermSign
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric
open GlobalTheory GlobalTheory.GoodMetric

theorem GlobalTheory.GoodMetric.antisymm_rename_sigmaCongrRight : ∀ (ι : Type) [Fintype ι] (m : ι → ℕ) (Q : MvPolynomial (Root m) ℝ)
    (w : ∀ τ, Equiv.Perm (Fin (m τ))),
    rename (Equiv.sigmaCongrRight w) (antisymm Q) = ((∏ τ, Equiv.Perm.sign (w τ) : ℤˣ) : ℤ) • antisymm Q := by sorry
