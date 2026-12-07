-- Prove2me | Theorems.hex_2c.hex_a8.Thm_GlobalTheory_T_exists_constant_smul_integral_of_fourth_power
-- name    : GlobalTheory.T.exists_constant_smul_integral_of_fourth_power
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:17:36.91459+00:00
-- url     : https://prove2.me/theorems/2ca89e57-ca36-535f-950a-3483c546161c
-- title:
--   T: exists constant smul integral of fourth power
-- statement:
--   The T construction uses the exists constant smul integral of fourth power property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConstantSmulIntegralOfFourthPowerStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConstantSmulIntegralOfFourthPowerStatement.lean#L8-L9

import Mathlib
import Definitions.hex_12.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstantSmulIntegralOfFourthPower
import Mathlib
import Definitions.hex_b7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemSuppOnIffIdemMulOfNatural
import Definitions.hex_c1.hex_95.Def_Formalism_LocalToGlobal_ProjectiveLattices_NonnegIffOfLiesTotal
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstantSmulIntegralOfFourthPowerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_constant_smul_integral_of_fourth_power : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (K ρ : Rul Xo c) (a : Comp Xo c → c.F), (∀ Z, a Z ≠ 0) → (∀ Z, GlobalTheory.FlatLine.idem Z * ρ ^ 4 = a Z • (GlobalTheory.FlatLine.idem Z * K)) → (∀ (w : HeightOneSpectrum (𝓞 c.F)), ∀ v ∈ valSet Xo c (algCls Xo c) w, 0 ≤ v K) → ∃ t : c.F, t ≠ 0 ∧ ∀ (w : HeightOneSpectrum (𝓞 c.F)), ∀ v ∈ valSet Xo c (algCls Xo c) w, 0 ≤ v (t • ρ) := by sorry
