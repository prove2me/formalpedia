-- Prove2me | Theorems.hex_01.hex_71.Thm_GlobalTheory_Mem_Isom_IsoMat_normInf_kap_le
-- name    : GlobalTheory.Mem.Isom.IsoMat.normInf_kap_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:50:21.861063+00:00
-- url     : https://prove2.me/theorems/01712c76-c208-50ba-9be0-f6e3746da6a3
-- title:
--   Iso Mat: norm Inf kap le
-- statement:
--   The Iso Mat construction uses the norm Inf kap le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTransportGroupsCuspFormsWeilDataIsometry.lean#L71-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTransportGroupsCuspFormsWeilDataIsometry.lean#L71-L72

import Mathlib
import Definitions.hex_ec.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousKapSymm
import Definitions.hex_76.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GelfandOperatorCommutesIsometryStatement
import Definitions.hex_10.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCuspidalIsometryTransportHermitianStatement
import Definitions.hex_12.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHaarFundamentalDomainIsometryTransportStatement
import Definitions.hex_7f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormInfIsometryConjLeConstMulStatement
import Definitions.hex_7a.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTransportGroupsCuspFormsWeilDataIsometry
import Theorems.hex_8f.hex_96.Thm_GlobalTheory_Mem_Isom_normInf_kap_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Mem Formalism.IndefR.Datum
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Isom
variable {D : D7}
open GlobalTheory.Mem.Isom.IsoMat
variable {V V' : HSp D} (I : IsoMat V V') {θ : InfF D}

theorem GlobalTheory.Mem.Isom.IsoMat.normInf_kap_le (hθ : IsInfFam θ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ g : GA D V, normInf θ V' (I.kap g) ≤ C * normInf θ V g := by sorry
