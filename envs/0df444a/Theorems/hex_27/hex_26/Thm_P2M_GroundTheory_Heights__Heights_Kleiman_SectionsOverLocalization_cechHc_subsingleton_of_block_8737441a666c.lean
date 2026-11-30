-- Prove2me | Theorems.hex_27.hex_26.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_cechHc_subsingleton_of_block_8737441a666c
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_cechHc_subsingleton_of_block_8737441a666c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:51:02.098518+00:00
-- url     : https://prove2.me/theorems/27260ebb-8c75-5f0d-8aca-37cd6e669834
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization cech Hc subsingleton of block 8737441a666c: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization cech Hc subsin
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization cech Hc subsingleton of block 8737441a666c construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization cech Hc subsingleton of block 8737441a666c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CechHcSubsingletonOfBlock.lean#L58-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CechHcSubsingletonOfBlock.lean#L58-L68

import Mathlib
import Definitions.hex_a0.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreFurther
import Definitions.hex_6f.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsMultiHomogIdealSpanSingleton
import Definitions.hex_0d.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CechHcSubsingletonOfBlock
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (cechHc quotPart Cell CechC cellMon cechZc cechBc)
noncomputable section
variable {F : Type} [Field F] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)]
  [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_cechHc_subsingleton_of_block_8737441a666c {V : Ideal (MvPolynomial (Σ k, ι k) F)} {k : K}
    (hk : ∀ i, (X ⟨k, i⟩ : MvPolynomial (Σ k, ι k) F) ∈ V) (m : K → ℤ) (n : ℕ) :
    Subsingleton (cechHc ι (quotPart F V) m n) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«cechHc_subsingleton_of_block» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_cechHc_subsingleton_of_block_8737441a666c
