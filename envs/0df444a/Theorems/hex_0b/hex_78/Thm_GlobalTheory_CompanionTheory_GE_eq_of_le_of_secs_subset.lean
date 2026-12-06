-- Prove2me | Theorems.hex_0b.hex_78.Thm_GlobalTheory_CompanionTheory_GE_eq_of_le_of_secs_subset
-- name    : GlobalTheory.CompanionTheory.GE.eq_of_le_of_secs_subset
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T22:59:05.843366+00:00
-- url     : https://prove2.me/theorems/0b782bfd-8891-5dc5-a44c-21acb69568ab
-- title:
--   GE: eq of le of secs subset
-- statement:
--   The GE construction uses the eq of le of secs subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoherentNoetherianMaximalSubsheaf.lean#L15-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoherentNoetherianMaximalSubsheaf.lean#L15-L31

import Mathlib
import Definitions.hex_48.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenHom
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_e8.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoherentNoetherianMaximalSubsheaf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
  GlobalTheory.CompanionTheory.GE.TwGen
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE

theorem GlobalTheory.CompanionTheory.GE.eq_of_le_of_secs_subset {X : Scheme.{0}} {P : X.Modules} {ι : Type*} (𝒰 : ι → X.Opens)
    (hcov : TopologicalSpace.IsOpenCover 𝒰) (haff : ∀ i, IsAffineOpen (𝒰 i)) {M B : Subobject P}
    (hM : (M : X.Modules).IsQuasicoherent) (hB : (B : X.Modules).IsQuasicoherent) (hle : M ≤ B)
    (h : ∀ i, secs B (𝒰 i) ⊆ secs M (𝒰 i)) : B = M := by sorry
