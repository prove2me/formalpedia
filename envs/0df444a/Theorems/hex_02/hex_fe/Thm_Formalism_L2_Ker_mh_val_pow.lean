-- Prove2me | Theorems.hex_02.hex_fe.Thm_Formalism_L2_Ker_mh_val_pow
-- name    : Formalism.L2.Ker.mh_val_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T17:42:44.430866+00:00
-- url     : https://prove2.me/theorems/02fe3f2c-77f8-5d6e-a161-addb938dd3a8
-- title:
--   Ker: mh val pow
-- statement:
--   The Ker construction uses the mh val pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LocalProductMeasures/HilbertNinetyNormOne.lean#L117-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LocalProductMeasures/HilbertNinetyNormOne.lean#L117-L119

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_b7.hex_86.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_HilbertNinetyNormOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)}

theorem Formalism.L2.Ker.mh_val_pow {b : 𝓞 E} (k : ℕ) : P.valuation E (b : E) ≤ WithZero.exp (-(k : ℤ)) ↔ b ∈ P.asIdeal ^ k := by sorry
