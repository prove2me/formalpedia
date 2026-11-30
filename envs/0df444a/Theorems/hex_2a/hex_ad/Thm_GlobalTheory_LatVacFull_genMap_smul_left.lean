-- Prove2me | Theorems.hex_2a.hex_ad.Thm_GlobalTheory_LatVacFull_genMap_smul_left
-- name    : GlobalTheory.LatVacFull.genMap_smul_left
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:26:58.363572+00:00
-- url     : https://prove2.me/theorems/2aad5e24-8c11-50c5-b326-e14668d7cfa1
-- title:
--   Lat Vac Full: gen Map smul left
-- statement:
--   The Lat Vac Full construction uses the gen Map smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ScaledMatrixMemRationalLattice.lean#L74-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ScaledMatrixMemRationalLattice.lean#L74-L78

import Mathlib
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinTensMemLatO
import Definitions.hex_c6.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ScaledMatrixMemRationalLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.LatVac
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LatVacFull
variable {D : D7}
variable (S T : HSp D) (s x y : Fin S.rank → D.host.E) (t u v : Fin T.rank → D.host.E) (a c : D.host.E)

theorem GlobalTheory.LatVacFull.genMap_smul_left : genMap S T 1 (c • x) t = star c • genMap S T 1 x t := by sorry
