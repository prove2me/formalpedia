-- Prove2me | Theorems.hex_45.hex_79.Thm_Formalism_L2_G_Model_partS_Hd
-- name    : Formalism.L2.G.Model.partS_Hd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T10:41:31.416549+00:00
-- url     : https://prove2.me/theorems/4579cdef-8d3e-4831-875b-1f2372eb47d5
-- title:
--   Model: part S Hd
-- statement:
--   The Model construction uses the part S Hd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/PolynomialThetaProduct.lean#L233-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/PolynomialThetaProduct.lean#L233-L243

import Definitions.hex_95.hex_e4.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_LetterB
import Definitions.hex_5b.hex_c5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_PolynomialThetaProduct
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
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
variable {S : Type} [Fintype S] [DecidableEq S]

theorem Formalism.L2.G.Model.partS_Hd (R : Type) [CommRing R] {k : ℕ} (d : S → ℕ) (μ : S × Fin k →₀ ℕ) (hμ : ∀ i, multideg μ i = d i)
    (s : S) : (monomial (partS μ s) (1 : R)) ∈ Hd R k (d s) := by sorry
