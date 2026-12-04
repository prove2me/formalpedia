-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.PairParam.aeval_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:19:11.095102+00:00
-- url     : https://prove2.me/submissions/15e44190-4875-4d74-8237-60730b28c4ee

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_7d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharpolyBlockAndInvariantUnderStabilizerNilradic
import Definitions.hex_fc.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwCentPreservesFlag
import Definitions.hex_ef.hex_e9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AevalIntertwining
import Definitions.hex_e2.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImgEqOfInvariant
import Theorems.hex_57.hex_b7.Thm_GlobalTheory_CompanionTheory_PairParam_aeval_restrict_coe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix PositivityTheory.Rg.BcB
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairParam
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
namespace GlobalTheory.CompanionTheory.PairParam
theorem _root_.solution (f : Module.End K V) (W : Submodule K V) (hW : ∀ x ∈ W, f x ∈ W) (p : K[X]) {w : V} (hw : w ∈ W) :
    aeval f p w ∈ W := by
  have := aeval_restrict_coe f W hW p ⟨w, hw⟩
  rw [← show _ = aeval f p w from this]
  exact Subtype.property _
end GlobalTheory.CompanionTheory.PairParam
