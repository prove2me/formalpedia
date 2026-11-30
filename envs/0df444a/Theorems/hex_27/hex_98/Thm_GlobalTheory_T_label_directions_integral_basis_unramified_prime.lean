-- Prove2me | Theorems.hex_27.hex_98.Thm_GlobalTheory_T_label_directions_integral_basis_unramified_prime
-- name    : GlobalTheory.T.label_directions_integral_basis_unramified_prime
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:17:23.940266+00:00
-- url     : https://prove2.me/theorems/27981c2e-6ab9-53bb-a478-f7826bd10753
-- title:
--   T: label directions integral basis unramified prime
-- statement:
--   The T construction uses the label directions integral basis unramified prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LabelDirectionsIntegralBasisUnramifiedPrimeStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LabelDirectionsIntegralBasisUnramifiedPrimeStatement.lean#L6-L7

import Mathlib
import Definitions.hex_fa.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelDirectionsIntegralBasisUnramifiedPrime
import Definitions.hex_1c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueEqZeroIffV
import Definitions.hex_86.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelDirectionsIntegralBasisUnramifiedPrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPowerSeries IsLocalRing ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FGDepth GlobalTheory.CharDepth GlobalTheory.FactorDepth GlobalTheory.IndefiniteRowSideFullHecke.TypedPartSplitPrimes GlobalTheory.PrimePart
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.label_directions_integral_basis_unramified_prime : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)] (p : ℕ) [Fact p.Prime] (T : CDVR) (io : c.F →+* T.Fr) (X : ValExt T p) (y : IntFr Xo c T io) (Ch : IntegralChartA3 Xo c T io y), UnramIn E p → ∀ [DecidableEq (Lt1 Dw)], ∃ L : Matrix (Lt1 Dw) (Fin (chD Ch.ch)) X.C, (∀ a b, IsIntV (vX_vp X) (L a b)) ∧ L * (Matrix.of fun e ℓ => lieVec Ch X ℓ e) = 1 ∧ (Matrix.of fun e ℓ => lieVec Ch X ℓ e) * L = 1 := by sorry
