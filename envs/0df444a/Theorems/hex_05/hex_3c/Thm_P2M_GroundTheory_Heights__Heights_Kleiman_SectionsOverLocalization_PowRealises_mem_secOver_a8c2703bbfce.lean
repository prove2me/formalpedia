-- Prove2me | Theorems.hex_05.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PowRealises_mem_secOver_a8c2703bbfce
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PowRealises_mem_secOver_a8c2703bbfce
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:01:22.413567+00:00
-- url     : https://prove2.me/theorems/053cd7ee-3e72-584b-a492-5d38b56f3d7d
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Pow Realises mem sec Over a8c2703bbfce: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Pow Realises mem s
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Pow Realises mem sec Over a8c2703bbfce construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Pow Realises mem sec Over a8c2703bbfce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistModNatMul.lean#L79-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistModNatMul.lean#L79-L83

import Mathlib
import Definitions.hex_b8.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestTer
import Definitions.hex_1b.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsFurtherRest
import Definitions.hex_7d.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailTail
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_db.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistModNatMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open scoped Pointwise
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
variable {F : Type} [Field F] {Ω : Type} [Field Ω] [Algebra F Ω]
variable {K : Type} [Fintype K] {ι : K → Type}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PowRealises_mem_secOver_a8c2703bbfce (y : (Σ k, ι k) → Ω) (n : K → ℤ) (s : Ω) :
    s ∈ secOver F y n ↔ ∀ c : ∀ k, ι k, (∀ k, y ⟨k, c k⟩ ≠ 0) →
      s * ∏ k, y ⟨k, c k⟩ ^ (-n k) ∈ chartRingOver F y c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«PowRealises».«mem_secOver» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PowRealises_mem_secOver_a8c2703bbfce
