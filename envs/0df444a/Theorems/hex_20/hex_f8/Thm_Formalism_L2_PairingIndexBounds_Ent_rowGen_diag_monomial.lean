-- Prove2me | Theorems.hex_20.hex_f8.Thm_Formalism_L2_PairingIndexBounds_Ent_rowGen_diag_monomial
-- name    : Formalism.L2.PairingIndexBounds.Ent.rowGen_diag_monomial
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:28:01.539126+00:00
-- url     : https://prove2.me/theorems/20f8a234-2cd6-5f03-b47e-26fb018d8ca0
-- title:
--   Ent: row Gen diag monomial
-- statement:
--   The Ent construction uses the row Gen diag monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/WeylComplementDetCoeffSpan.lean#L63-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/WeylComplementDetCoeffSpan.lean#L63-L89

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_3a.hex_e8.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_WeylComplementDetCoeffSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
variable {R : Type*} [CommRing R]

theorem Formalism.L2.PairingIndexBounds.Ent.rowGen_diag_monomial {n : ℕ} (a : Fin n) (d : Fin n × Fin n →₀ ℕ) (c : R) :
    rowGen R a a (monomial d c) = Polynomial.C (monomial d c) *
      (Polynomial.X + 1) ^ (∑ v ∈ d.support, if v.1 = a then d v else 0) := by sorry
