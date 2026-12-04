-- Prove2me | Theorems.hex_20.hex_62.Thm_GlobalTheory_TameVal_locK_mem_coeff
-- name    : GlobalTheory.TameVal.locK_mem_coeff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:30:40.132657+00:00
-- url     : https://prove2.me/theorems/20624e69-a3d0-5802-9515-d22ad18d3f52
-- title:
--   Tame Val: loc K mem coeff
-- statement:
--   The Tame Val construction uses the loc K mem coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExpNegOneLtOne.lean#L124-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExpNegOneLtOne.lean#L124-L152

import Mathlib
import Definitions.hex_27.hex_89.Def_Formalism_LocalToGlobal_Columns_ScaledRamifiedLattice
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_55.hex_44.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExpNegOneLtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
noncomputable section
open GlobalTheory GlobalTheory.TameVal
open Formalism.L2.Host
variable {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.TameVal.locK_mem_coeff : ∀ (Z : Dat), Z.Ok → ∀ (m0 : Fin Z.R.m → Formalism.L2.Host.HChar Z.X.E) (eta : Formalism.L2.Host.HChar Z.X.E), Z.Ch.Tied Z.sig0 (fun j τ => (Z.W.row τ).e j) m0 eta → ∀ (j : Fin Z.R.m) (P : HeightOneSpectrum (𝓞 Z.X.E)) (x : Z.X.Eˣ), ∃ k : Z.X.K, Z.sig0 k = (((m0 j).locK P x : ℂˣ) : ℂ) := by sorry
