-- Prove2me | Theorems.hex_29.hex_9d.Thm_GlobalTheory_WeylGL_Tj_eq
-- name    : GlobalTheory.WeylGL.Tj_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T13:45:52.0191+00:00
-- url     : https://prove2.me/theorems/299de8c9-f540-5bfb-8bfd-9c1f4d205fbb
-- title:
--   Weyl GL: Tj eq
-- statement:
--   The Weyl GL construction uses the Tj eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalHeckeValuesSameParameters.lean#L145-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalHeckeValuesSameParameters.lean#L145-L153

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

theorem GlobalTheory.WeylGL.Tj_eq (h0 : ϖ ≠ 0) (j : ℕ) :
    Tj ℂ n (Ov E P) ϖ j = dosetInd ℂ (GLint (Fin n) (Ov E P)) (tor h0 fun i => if (i : ℕ) < j then 1 else 0) := by sorry
