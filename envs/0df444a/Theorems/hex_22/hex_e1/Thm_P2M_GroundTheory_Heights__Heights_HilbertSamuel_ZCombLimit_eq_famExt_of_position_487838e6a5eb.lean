-- Prove2me | Theorems.hex_22.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZCombLimit_eq_famExt_of_position_487838e6a5eb
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZCombLimit_eq_famExt_of_position_487838e6a5eb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:13:17.361861+00:00
-- url     : https://prove2.me/theorems/22e1574f-6001-535d-bb58-751dc8cb5c0c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel ZComb Limit eq fam Ext of position 487838e6a5eb: P2 M Ground Theory Heights  Heights Hilbert Samuel ZComb Limit eq fam Ext of position 487838e6a5eb
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel ZComb Limit eq fam Ext of position 487838e6a5eb construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel ZComb Limit eq fam Ext of position 487838e6a5eb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PZCombLimit.lean#L51-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PZCombLimit.lean#L51-L110

import Mathlib
import Definitions.hex_49.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsZCombLimit
import Definitions.hex_95.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHilbert
import Definitions.hex_b5.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmAExpand
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_a7.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PGenericFibreDim
import Definitions.hex_d6.hex_f6.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IntToRat
import Definitions.hex_e0.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZCombLimit
import Theorems.hex_fd.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_Inter_famExt_apply_175dede7bc86
import Theorems.hex_15.hex_86.Thm_P2M_GroundTheory_Heights__Heights_Inter_famExt_basis_49b303483717
import Theorems.hex_7d.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_Inter_fam_snoc_zpow_be457e2d980a
import Theorems.hex_16.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Inter_fam_update_eq_snoc_8276b4e1bae1
import Theorems.hex_7f.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Inter_hermLine_eq_of_9e6d78ade988
import Theorems.hex_06.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_Inter_isSmoothHerm_hermZpow_47ad9a4aea08
import Theorems.hex_af.hex_de.Thm_P2M_GroundTheory_Heights__Heights_Inter_isSmoothHerm_tensor_ef70dcc84f59

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.Inter (famExt famExt_apply famExt_basis hermZpow hermLine_eq_of isSmoothHerm_tensor
  isSmoothHerm_hermZpow fam_update_eq_snoc fam_snoc_zpow)
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.ZCombLimit
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {J : Ideal (MRing ι) → (n : ℕ) → (Fin n → HermLine ι) → ℝ} {P : Ideal (MRing ι)} {n : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZCombLimit_eq_famExt_of_position_487838e6a5eb (Q : HermLine ι → Prop) (e : Fin 2 → HermLine ι) (Z : HermLine ι) (w : Fin 2 → ℝ)
    (he : ∀ i, Q (e i)) (hZ : Q Z)
    (hposition : ∀ (L : Fin n → HermLine ι) (a : Fin n), (∀ j, Q (L j)) →
      J P n (Function.update L a Z) =
        w 0 * J P n (Function.update L a (e 0)) + w 1 * J P n (Function.update L a (e 1)))
    (T : Finset (Fin n)) (t : Fin n → Fin 2) :
    J P n (fun j => if j ∈ T then Z else e (t j)) =
      famExt J P n e (fun j => if j ∈ T then w else Pi.single (t j) 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ZCombLimit».«eq_famExt_of_position» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZCombLimit_eq_famExt_of_position_487838e6a5eb
