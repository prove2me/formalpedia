-- Prove2me | Theorems.hex_48.hex_9d.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_arch
-- name    : Formalism.MainNotions.LatticeGluingRadicals.j_arch
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:12:51.019353+00:00
-- url     : https://prove2.me/theorems/489df93c-99ef-5d53-8c90-c34208507b10
-- title:
--   Lattice Gluing Radicals: j arch
-- statement:
--   The Lattice Gluing Radicals construction uses the j arch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L7140-L7225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L7140-L7225

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Module
variable {E : Type} [Field E] [StarRing E]

theorem Formalism.MainNotions.LatticeGluingRadicals.j_arch (τ : E →+* ℂ) (hτ : ∀ x : E, τ (star x) = starRingEnd ℂ (τ x)) {e : ℕ}
    (a c : Fin e → E) (ra rc : Fin e → ℝ) (ha : ∀ i, τ (a i) = (ra i : ℂ)) (hc : ∀ i, τ (c i) = (rc i : ℂ))
    (pa : ∀ i, 0 < ra i) (pc : ∀ i, 0 < rc i) (B : Matrix (Fin e) (Fin e) E)
    (hb : ∀ (x : Fin e → E) (j : Fin e), ‖τ (∑ i, star (x i) * B i j)‖ ≤
      2 * Real.sqrt (∑ i, ‖τ (x i)‖ ^ 2 * ra i) * Real.sqrt (rc j)) :
    ‖τ B.det‖ ^ 2 ≤ 4 ^ e * (∏ i, ra i) * ∏ j, rc j := by sorry
