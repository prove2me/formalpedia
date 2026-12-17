-- Prove2me | Theorems.hex_0c.hex_59.Thm_GlobalTheory_T_p_adic_norm_le_one_iff_valuation
-- name    : GlobalTheory.T.p_adic_norm_le_one_iff_valuation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:06:06.826564+00:00
-- url     : https://prove2.me/theorems/0c5997fa-8653-5ca7-b1d1-1201460dd09d
-- title:
--   T: p adic norm le one iff valuation
-- statement:
--   The T construction uses the p adic norm le one iff valuation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PAdicNormLeOneIffValuationStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PAdicNormLeOneIffValuationStatement.lean#L8-L9

import Mathlib
import Definitions.hex_59.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicNormLeOneIffValuation
import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_ea.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicNormLeOneIffValuationStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.CompHt GlobalTheory.AllWt
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.p_adic_norm_le_one_iff_valuation : ∀ {K : Type} [Field K] [NumberField K] (la : HeightOneSpectrum (𝓞 K)) (p : ℕ) [Fact p.Prime] (T : CDVR) (io : K →+* T.Fr) (e : ℕ), OverLa la T.V io e → ∀ (k : T.Fr →+* ℂ_[p]) (kO : T.V →+* 𝓞_ℂ_[p]), (∀ a, algebraMap 𝓞_ℂ_[p] ℂ_[p] (kO a) = k (algebraMap T.V T.Fr a)) → ∀ a : K, ‖k (io a)‖ ≤ 1 ↔ la.valuation K a ≤ 1 := by sorry
