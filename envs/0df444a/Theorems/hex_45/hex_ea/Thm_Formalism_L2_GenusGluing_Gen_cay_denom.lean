-- Prove2me | Theorems.hex_45.hex_ea.Thm_Formalism_L2_GenusGluing_Gen_cay_denom
-- name    : Formalism.L2.GenusGluing.Gen.cay_denom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:47:42.561436+00:00
-- url     : https://prove2.me/theorems/45ea3666-720a-59d3-b5c8-af5a8a2aa482
-- title:
--   Gen: cay denom
-- statement:
--   The Gen construction uses the cay denom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GenusGluing/GenusApproximation/GenusApproximationProofs/Cayley.lean#L101-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GenusGluing/GenusApproximation/GenusApproximationProofs/Cayley.lean#L101-L111

import Definitions.hex_68.hex_ad.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_FactsW
import Definitions.hex_36.hex_e8.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_IdempotentCalculationHolds
import Definitions.hex_b6.hex_3f.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_GlueSmulSame
import Definitions.hex_ed.hex_2b.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_Cayley
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GenusGluing Formalism.L2.GenusGluing.Gen
open NumberField IsDedekindDomain Matrix Formalism.L2.Col
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem Formalism.L2.GenusGluing.Gen.cay_denom {n : ℕ} (Y : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) :
    ∃ d : 𝓞 F, d ≠ 0 ∧ IntM (Formalism.L2.Herm.intAf F E) (iA F E (algebraMap (𝓞 F) E d) • Y) := by sorry
