-- Prove2me | Theorems.hex_3d.hex_92.Thm_GlobalTheory_CompanionTheory_BZMirJac_ker_comp_mkQ
-- name    : GlobalTheory.CompanionTheory.BZMirJac.ker_comp_mkQ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:13:23.615744+00:00
-- url     : https://prove2.me/theorems/3d92393b-d5d1-527d-a979-7e9fc65dcff9
-- title:
--   BZMir Jac: ker comp mk Q
-- statement:
--   The BZMir Jac construction uses the ker comp mk Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerCharEqOneOfMemUnipRad.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerCharEqOneOfMemUnipRad.lean#L38-L40

import Mathlib
import Definitions.hex_dd.hex_db.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_RightWhit
import Definitions.hex_0f.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicTwistedKernelDerivativeZero
import Definitions.hex_8e.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetPhiMinusEquiv
import Definitions.hex_f9.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionMirabolicTwistedKernel
import Definitions.hex_9f.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerCharEqOneOfMemUnipRad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZMirJac
variable {M V X Y : Type} [Group M] [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y]

theorem GlobalTheory.CompanionTheory.BZMirJac.ker_comp_mkQ (K₁ K : Submodule ℂ V) (q : (V ⧸ K₁) →ₗ[ℂ] X) (e : LinearMap.ker q = K.map K₁.mkQ)
    (hle : K₁ ≤ K) : LinearMap.ker (q ∘ₗ K₁.mkQ) = K := by sorry
