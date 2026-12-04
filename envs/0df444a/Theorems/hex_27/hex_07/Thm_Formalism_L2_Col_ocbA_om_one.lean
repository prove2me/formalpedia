-- Prove2me | Theorems.hex_27.hex_07.Thm_Formalism_L2_Col_ocbA_om_one
-- name    : Formalism.L2.Col.ocbA_om_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:10:48.991236+00:00
-- url     : https://prove2.me/theorems/27075809-849a-55c0-b224-1439999ca42a
-- title:
--   Col: ocb A om one
-- statement:
--   The Col construction uses the ocb A om one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ReductionExistsInLatticeStabilizerHolds.lean#L90-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ReductionExistsInLatticeStabilizerHolds.lean#L90-L96

import Definitions.hex_0a.hex_77.Def_Formalism_LocalToGlobal_Columns_OcbPhiFIdxFPos
import Definitions.hex_5d.hex_8d.Def_Formalism_LocalToGlobal_Columns_OcbTIntOfStab
import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem Formalism.L2.Col.ocbA_om_one {k K : Type} [CommRing k] [Field K] {a b : ℕ} (mu : k → K) (v : k → ℤ) (sq : K)
    (h : (Fin b → k) ≃ₗ[k] (Fin b → k)) (Φ : Loc.SF k K a b) (x : (Fin a → k) →ₗ[k] (Fin b → k)) :
    Loc.om mu v sq 1 h Φ x = Loc.om (a := a) mu v sq 1 h (fun _ => 1) 0 * Φ (h.symm.toLinearMap ∘ₗ x) := by sorry
