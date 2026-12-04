-- Prove2me | Theorems.hex_17.hex_d6.Thm_GlobalTheory_SplitCentral_central
-- name    : GlobalTheory.SplitCentral.central
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:28:52.158419+00:00
-- url     : https://prove2.me/theorems/17d63002-4af7-5e05-98f4-f5a3c42fbcd8
-- title:
--   Split Central: central
-- statement:
--   The Split Central construction uses the central property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapMulScalar.lean#L103-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapMulScalar.lean#L103-L135

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_58.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapMulScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitCentral

theorem GlobalTheory.SplitCentral.central : ∀ {D : D7} (V : HSp D) (e : Formalism.L2.Theta.AE D) (ϖ : D.host.E), IsSplitIdem D e → ϖ ≠ 0 → ∃ ζ : GA D V, SuppAt e V ζ ∧ (∀ g, Commute ζ g) ∧ ∀ (d : List ℤ) (α : GA D V), DivAt V e ϖ d α → DivAt V e ϖ (d.map (· + 1)) (α * ζ) := by sorry
