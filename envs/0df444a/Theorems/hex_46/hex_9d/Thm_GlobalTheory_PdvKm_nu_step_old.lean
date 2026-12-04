-- Prove2me | Theorems.hex_46.hex_9d.Thm_GlobalTheory_PdvKm_nu_step_old
-- name    : GlobalTheory.PdvKm.nu_step_old
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:16:25.157787+00:00
-- url     : https://prove2.me/theorems/469d7dda-872a-5f8c-be7a-60df028a11b6
-- title:
--   Pdv Km: nu step old
-- statement:
--   The Pdv Km construction uses the nu step old property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/KernelRationalReferenceTuple.lean#L17-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/KernelRationalReferenceTuple.lean#L17-L32

import Mathlib
import Definitions.hex_d9.hex_02.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_JetsRationalOfKernelRationality
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_3c.hex_87.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_KerEntHyp
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_0f.hex_07.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_KernelRationalReferenceTuple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.PdvKm
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.MainNotions Formalism.L2.Ker

theorem GlobalTheory.PdvKm.nu_step_old (D : D7) (u : D.what₂.Word) (μ : D.what₂.Tup) (i : ℕ) (hi : i + 1 < D.R.m) (τ : D.what₂.Tau) (r : ℕ) :
    DV.nuRow D u (i + 2) τ r - DV.nuRow D u (i + 1) τ r =
      (((D.chTw u μ).sSharp (i + 1) τ : ℤ) : ℝ) - (((D.chTw u μ).sDiv i τ : ℤ) : ℝ) := by sorry
