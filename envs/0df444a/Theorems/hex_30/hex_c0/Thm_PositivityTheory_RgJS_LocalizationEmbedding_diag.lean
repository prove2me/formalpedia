-- Prove2me | Theorems.hex_30.hex_c0.Thm_PositivityTheory_RgJS_LocalizationEmbedding_diag
-- name    : PositivityTheory.RgJS.LocalizationEmbedding.diag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:03:03.70001+00:00
-- url     : https://prove2.me/theorems/30c02c88-ba8b-5b51-a051-43da98385f7c
-- title:
--   Localization Embedding: diag
-- statement:
--   The Localization Embedding construction uses the diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/PaddingMonotonicity/CauchyLocalOfCauchy.lean#L129-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/PaddingMonotonicity/CauchyLocalOfCauchy.lean#L129-L161

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_55.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_PaddingMonotonicity_CauchyLocalOfCauchy
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset GroundTheory.Automorphic GroundTheory.Automorphic.Spherical
open scoped ComplexConjugate
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.LocalizationEmbedding

theorem PositivityTheory.RgJS.LocalizationEmbedding.diag (hC : Cauchy) (hS : SchurJT) {n q : ℕ} (hq : 2 ≤ q) {s : ℂ} (hs : 1 < s.re) (z : Fin n → ℂˣ)
    (hz : ∀ i, ‖(z i : ℂ)‖ ≤ Real.sqrt q) :
    HasSum (fun L : {l : Fin n → ℕ // Antitone l} => ‖evalAt z (schur fun i => (L.1 i : ℤ))‖ ^ 2 *
      ((q : ℝ) ^ (-s.re)) ^ (∑ i, L.1 i)) (‖∏ a, ∏ b, (1 - (z a : ℂ) * conj (z b : ℂ) * (((q : ℝ) ^ (-s.re) : ℝ) : ℂ))⁻¹‖) := by sorry
