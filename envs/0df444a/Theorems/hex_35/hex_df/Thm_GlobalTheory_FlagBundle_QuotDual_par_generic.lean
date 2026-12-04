-- Prove2me | Theorems.hex_35.hex_df.Thm_GlobalTheory_FlagBundle_QuotDual_par_generic
-- name    : GlobalTheory.FlagBundle.QuotDual.par_generic
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:21:25.851575+00:00
-- url     : https://prove2.me/theorems/35df840a-7902-5394-86fd-7e9708df7fcf
-- title:
--   Quot Dual: par generic
-- statement:
--   The Quot Dual construction uses the par generic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLatticeDualBasisQuotientFrameBlock.lean#L51-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLatticeDualBasisQuotientFrameBlock.lean#L51-L53

import Mathlib
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
import Definitions.hex_99.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLatticeDualBasisQuotientFrameBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier GlobalTheory.FlagBundle
noncomputable section
open GlobalTheory GlobalTheory.FlagBundle GlobalTheory.FlagBundle.QuotDual
variable {ι : Type} {m k : ι → ℕ} {K : Type} [Field K]
variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
variable {M : RatModel F Ω} {S : Fr M m k} {A₀ : Mat m Ω}

theorem GlobalTheory.FlagBundle.QuotDual.par_generic (h₀ : A₀ ∈ S.S (genericPoint M.Z)) {z : M.Z} {A : Mat m Ω} (hA : A ∈ S.S z) :
    Par k (M.O (genericPoint M.Z)).toSubring (A * A₀⁻¹) := by sorry
