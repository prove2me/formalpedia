-- Prove2me | Theorems.hex_18.hex_be.Thm_PositivityTheory_EqVol_eq_sum_coordR
-- name    : PositivityTheory.EqVol.eq_sum_coordR
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:17:25.900128+00:00
-- url     : https://prove2.me/theorems/18be4d0d-091a-58bc-9631-411e52f12574
-- title:
--   Eq Vol: eq sum coord R
-- statement:
--   The Eq Vol construction uses the eq sum coord R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/ExistsDualBasis.lean#L124-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/ExistsDualBasis.lean#L124-L142

import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_20.hex_d0.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_DiagMulVecTmul
import Definitions.hex_9b.hex_32.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_ExistsDualBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.EqVol
open Matrix NumberField IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Cmp
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ}
variable (l : (Fin N → E) →ₗ[F] F) (R : Type) [CommRing R] [Algebra F R]
variable {R}

theorem PositivityTheory.EqVol.eq_sum_coordR {k : ℕ} {y : Fin k → Fin N → E} {l : Fin k → (Fin N → E) →ₗ[F] F}
    (h : ∀ x, x = ∑ j, l j x • y j) (z : Fin N → R ⊗[F] E) : z = ∑ j, fun i => coordR (l j) R z ⊗ₜ[F] y j i := by sorry
