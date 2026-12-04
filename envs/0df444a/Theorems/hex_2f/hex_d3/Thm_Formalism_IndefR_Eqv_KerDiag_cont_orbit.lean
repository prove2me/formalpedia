-- Prove2me | Theorems.hex_2f.hex_d3.Thm_Formalism_IndefR_Eqv_KerDiag_cont_orbit
-- name    : Formalism.IndefR.Eqv.KerDiag.cont_orbit
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:12:53.574403+00:00
-- url     : https://prove2.me/theorems/2fd36db0-9a61-5aa9-a89c-1223c174e3c8
-- title:
--   Ker Diag: cont orbit
-- statement:
--   The Ker Diag construction uses the cont orbit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/DensLow.lean#L101-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/DensLow.lean#L101-L143

import Definitions.hex_3f.hex_9e.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_VanishTranslates
import Definitions.hex_c6.hex_53.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ApproxId
import Definitions.hex_27.hex_8a.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_DensLow
import Theorems.hex_ad.hex_12.Thm_PI_KFinSmoothW_Gard_cont_orbit
import Theorems.hex_b1.hex_82.Thm_PI_KFinSmoothW_cont_orbit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Matrix Topology Filter
open Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.SchurOrthogonalityAlt
open scoped InnerProductSpace ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.KerDiag
attribute [local instance] Formalism.BasicNotions.Host.cmStar Matrix.normedAddCommGroup Matrix.normedSpace
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S) (τ : D.what₂.Tau)

theorem Formalism.IndefR.Eqv.KerDiag.cont_orbit {ℓ : M.H τ →ₗ[ℂ] ℂ} (hℓ : Sobolev₂ (lieAt V τ) (M.rep τ) ℓ) {w : M.H τ} (hw : w ∈ M.sm τ) :
    Continuous fun h : PI.UpqRep.UJ (M.ε τ) => ℓ (M.σ τ (PI.UpqRep.umat h) w) := by sorry
