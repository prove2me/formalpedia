-- Prove2me | Theorems.hex_04.hex_73.Thm_GlobalTheory_CompanionTheory_FixW_coi_prod
-- name    : GlobalTheory.CompanionTheory.FixW.coi_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:51:30.825401+00:00
-- url     : https://prove2.me/theorems/04734f9d-6511-5023-bc0f-e20447eeb71c
-- title:
--   Fix W: coi prod
-- statement:
--   The Fix W construction uses the coi prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemFixedIffIdempotentSum.lean#L18-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemFixedIffIdempotentSum.lean#L18-L32

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_dc.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrthogonalIdempotentsOfPowPrimeEqSelf
import Definitions.hex_88.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemFixedIffIdempotentSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FixW
variable {R I J : Type} [CommRing R] [Fintype I] [Fintype J]

theorem GlobalTheory.CompanionTheory.FixW.coi_prod {f : I → R} {g : J → R} (hf : CompleteOrthogonalIdempotents f)
    (hg : CompleteOrthogonalIdempotents g) :
    CompleteOrthogonalIdempotents fun p : I × J => f p.1 * g p.2 := by sorry
