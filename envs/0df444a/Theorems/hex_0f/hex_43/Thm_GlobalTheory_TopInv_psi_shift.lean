-- Prove2me | Theorems.hex_0f.hex_43.Thm_GlobalTheory_TopInv_psi_shift
-- name    : GlobalTheory.TopInv.psi_shift
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:46:37.372167+00:00
-- url     : https://prove2.me/theorems/0f430316-7a25-5ae1-9281-95bd3f0c14df
-- title:
--   Top Inv: psi shift
-- statement:
--   The Top Inv construction uses the psi shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DatumPeriodicMulLatticeFinal.lean#L250-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DatumPeriodicMulLatticeFinal.lean#L250-L275

import Mathlib
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
noncomputable section
open GlobalTheory GlobalTheory.TopInv
open Formalism.L2.Col.LocE Formalism.L2.Col.Loc
variable {E K : Type} [Field E] [NumberField E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem GlobalTheory.TopInv.psi_shift (hq0 : (q : E) ≠ 0) (psi : E → K) (D a b : ℕ) (hD : a + b ≤ D)
    (hadd : ∀ x y : E, IntAt P ((q : E) ^ D * x) → IntAt P ((q : E) ^ D * y) → psi (x + y) = psi x * psi y)
    (hint : ∀ x : E, IntAt P x → psi x = 1) {n : ℕ} (η ζ : Sp E n →ₗ[E] E) (y : Sp E n) (e : ℤ)
    (hη : ∀ i, IntAt P ((q : E) ^ a * η (Pi.single i 1))) (hζ : ∀ i, IntAt P (ζ (Pi.single i 1) / (q : E) ^ b))
    (hy : ∀ i, IntAt P ((q : E) ^ b * y i)) : psi ((e : E) * (η + ζ) y) = psi ((e : E) * η y) := by sorry
