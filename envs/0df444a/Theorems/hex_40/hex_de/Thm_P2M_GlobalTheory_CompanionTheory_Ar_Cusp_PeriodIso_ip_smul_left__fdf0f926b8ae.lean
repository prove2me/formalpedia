-- Prove2me | Theorems.hex_40.hex_de.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Cusp_PeriodIso_ip_smul_left__fdf0f926b8ae
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Cusp_PeriodIso_ip_smul_left__fdf0f926b8ae
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:47:42.269187+00:00
-- url     : https://prove2.me/theorems/40dea92a-e8c6-5259-89fe-c179fbbd44b2
-- title:
--   P2 M Global Theory Companion Theory Ar Cusp Period Iso ip smul left  fdf0f926b8ae: P2 M Global Theory Companion Theory Ar Cusp Period Iso ip smul left  fdf0f926b8ae
-- statement:
--   The P2 M Global Theory Companion Theory Ar Cusp Period Iso ip smul left  fdf0f926b8ae construction uses the P2 M Global Theory Companion Theory Ar Cusp Period Iso ip smul left  fdf0f926b8ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsometryPreservesHermitianAndAction.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsometryPreservesHermitianAndAction.lean#L18-L20

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_fa.hex_58.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsometryPreservesHermitianAndAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PeriodIso
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]

theorem P2M_GlobalTheory_CompanionTheory_Ar_Cusp_PeriodIso_ip_smul_left__fdf0f926b8ae (R : RiemLat E g Λ) (c : ℂ) (x y : Fin g → ℂ) :
    R.ip (c • x) y = star c * R.ip x y := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Cusp».«PeriodIso».«ip_smul_left'» := P2M_GlobalTheory_CompanionTheory_Ar_Cusp_PeriodIso_ip_smul_left__fdf0f926b8ae
