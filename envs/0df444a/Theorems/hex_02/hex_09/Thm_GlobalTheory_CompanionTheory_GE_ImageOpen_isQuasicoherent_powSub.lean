-- Prove2me | Theorems.hex_02.hex_09.Thm_GlobalTheory_CompanionTheory_GE_ImageOpen_isQuasicoherent_powSub
-- name    : GlobalTheory.CompanionTheory.GE.ImageOpen.isQuasicoherent_powSub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T22:58:41.024508+00:00
-- url     : https://prove2.me/theorems/0209c3cb-e3bf-5b1c-99ce-7d834c30cf2b
-- title:
--   Image Open: is Quasicoherent pow Sub
-- statement:
--   The Image Open construction uses the is Quasicoherent pow Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedSystemRestrictionSubobject.lean#L119-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedSystemRestrictionSubobject.lean#L119-L122

import Mathlib
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_1b.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSections
import Definitions.hex_e3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSections
import Definitions.hex_ce.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSections
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_99.hex_94.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_QcohLocal
import Definitions.hex_62.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedSystemRestrictionSubobject
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.ImageOpen

theorem GlobalTheory.CompanionTheory.GE.ImageOpen.isQuasicoherent_powSub {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    {Y : Scheme.{0}} [Y.Over (Spec (.of A))] (M : Y.Modules) [M.IsQuasicoherent] (n : ℕ) :
    ((powSub I M (n + 1) : Subobject M) : Y.Modules).IsQuasicoherent := by sorry
