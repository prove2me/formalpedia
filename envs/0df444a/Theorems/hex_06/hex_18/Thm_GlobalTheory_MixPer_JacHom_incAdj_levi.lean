-- Prove2me | Theorems.hex_06.hex_18.Thm_GlobalTheory_MixPer_JacHom_incAdj_levi
-- name    : GlobalTheory.MixPer.JacHom.incAdj_levi
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T20:50:50.407911+00:00
-- url     : https://prove2.me/theorems/06184b6b-8d1a-5b4a-9ae0-3b45e074cc59
-- title:
--   Jac Hom: inc Adj levi
-- statement:
--   The Jac Hom construction uses the inc Adj levi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JacobiActionTargetFlagUnipotentHomEquivariant.lean#L216-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JacobiActionTargetFlagUnipotentHomEquivariant.lean#L216-L219

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_71.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiActionTargetFlagUnipotentHomEquivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MixPer GlobalTheory.MixPer.JacHom
variable {D : D7}
variable (ψ : AddChar (AF D.host.F) ℂ) {T T₀ : HSp D} {ρ : ℕ} (d : HypDec T T₀ ρ) (S : HSp D) (y : Mx D S.rank ρ)

theorem GlobalTheory.MixPer.JacHom.incAdj_levi (hy : ∀ u ∈ UX D ρ, y ⬝ u.1 = y) {u : GL (Fin ρ) (AE D)} (hu : u ∈ UX D ρ) :
    mt T (d.levi u) ⬝ d.incAdj S y = d.incAdj S y := by sorry
