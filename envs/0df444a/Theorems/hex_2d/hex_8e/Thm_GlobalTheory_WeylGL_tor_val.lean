-- Prove2me | Theorems.hex_2d.hex_8e.Thm_GlobalTheory_WeylGL_tor_val
-- name    : GlobalTheory.WeylGL.tor_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T13:45:07.817569+00:00
-- url     : https://prove2.me/theorems/2d8e93d0-f317-56e8-aa2a-4096ee03d064
-- title:
--   Weyl GL: tor val
-- statement:
--   The Weyl GL construction uses the tor val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalHeckeValuesSameParameters.lean#L133-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalHeckeValuesSameParameters.lean#L133-L134

import Mathlib
import Definitions.hex_24.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfPolarized
import Definitions.hex_7d.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ElementaryDivisorsMulMinusculeTopTermStatement
import Definitions.hex_75.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalHeckeValuesSameParameters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField Formalism.UG GlobalTheory.SphPar GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.WeylGL
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {n : ℕ} {ϖ : P.adicCompletion E}

theorem GlobalTheory.WeylGL.tor_val (h0 : ϖ ≠ 0) (a : Fin n → ℤ) :
    (tor h0 a : Matrix (Fin n) (Fin n) (P.adicCompletion E)) = Matrix.diagonal fun i => ϖ ^ a i := by sorry
