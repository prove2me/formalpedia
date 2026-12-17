-- Prove2me | Theorems.hex_41.hex_78.Thm_P2M_GlobalTheory_T_not_dvd_deg_of_no_torsion_in_kernel__211585e98062
-- name    : P2M_GlobalTheory_T_not_dvd_deg_of_no_torsion_in_kernel__211585e98062
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:48:01.160152+00:00
-- url     : https://prove2.me/theorems/4178c803-68a7-5702-a9d9-f7dac37f9dfb
-- title:
--   P2 M Global Theory T not dvd deg of no torsion in kernel  211585e98062: P2 M Global Theory T not dvd deg of no torsion in kernel  211585e98062
-- statement:
--   The P2 M Global Theory T not dvd deg of no torsion in kernel  211585e98062 construction uses the P2 M Global Theory T not dvd deg of no torsion in kernel  211585e98062 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NotDvdDegOfNoTorsionInKernelStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NotDvdDegOfNoTorsionInKernelStatement.lean#L10-L11

import Mathlib
import Definitions.hex_42.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotDvdDegOfNoTorsionInKernel
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotDvdDegOfNoTorsionInKernelStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_not_dvd_deg_of_no_torsion_in_kernel__211585e98062 : ∀ (K : Type) [Field K] (l : ℕ) [Fact l.Prime], (l : K) ≠ 0 → ∀ (A B : AbVar K) (h : A ⟶ B), IsIsogeny h → (∀ x : A.Pt, x ^ l = 1 → x ≫ h.hom = 1 → x = 1) → ¬ l ∣ deg h := by sorry

alias «GlobalTheory».«T».«not_dvd_deg_of_no_torsion_in_kernel'» := P2M_GlobalTheory_T_not_dvd_deg_of_no_torsion_in_kernel__211585e98062
