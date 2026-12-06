-- Prove2me | Theorems.hex_1f.hex_ab.Thm_GlobalTheory_ThK_PlaneEv_at_mul_right_of
-- name    : GlobalTheory.ThK.PlaneEv.at_mul_right_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:15:26.555461+00:00
-- url     : https://prove2.me/theorems/1fab7f35-0c93-5a14-a4d2-ee366da8b3f6
-- title:
--   Plane Ev: at mul right of
-- statement:
--   The Plane Ev construction uses the at mul right of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxCoordinatesInsertZero.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxCoordinatesInsertZero.lean#L39-L41

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_07.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneZeroInsertionLinearApply
import Definitions.hex_b9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesInsertZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneEv
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK

theorem GlobalTheory.ThK.PlaneEv.at_mul_right_of {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {a b c : Type}
    [Fintype b] {z : Matrix a b (AE F E)} (hz : At (evI F) z) (N : Matrix b c (AE F E)) : At (evI F) (z * N) := by sorry
