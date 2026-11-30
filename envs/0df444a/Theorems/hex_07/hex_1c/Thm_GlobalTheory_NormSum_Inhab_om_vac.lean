-- Prove2me | Theorems.hex_07.hex_1c.Thm_GlobalTheory_NormSum_Inhab_om_vac
-- name    : GlobalTheory.NormSum.Inhab.om_vac
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:56:00.930704+00:00
-- url     : https://prove2.me/theorems/071c026e-a208-5691-a8cd-526c922568a3
-- title:
--   Inhab: om vac
-- statement:
--   The Inhab construction uses the om vac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPairSpherical.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPairSpherical.lean#L12-L18

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_4d.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SphericalPair
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_f5.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPairSpherical
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.Inhab

theorem GlobalTheory.NormSum.Inhab.om_vac {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (hc : Crv D cc δ) {a d : ℕ}
    {e0 : VC D a d → ℂ} (he : e0 ∈ Th D (tor0 D cc δ) (stdL D a) (stdL D d)) (W : WeilO D cc δ a d e0)
    (h1 : ∀ u, IntU D u → W.chV.f u = 1) (h2 : ∀ u, IntU D u → W.chV'.f u = 1)
    (k : GA D a) (hk : k ∈ intG D a) (k' : GA D d) (hk' : k' ∈ intG D d) : W.Om k k' e0 = e0 := by sorry
