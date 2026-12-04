-- Prove2me | Theorems.hex_11.hex_59.Thm_P2M_GlobalTheory_RallisCusp_mul_mul_mul_eq_zero__3cd939199ef7
-- name    : P2M_GlobalTheory_RallisCusp_mul_mul_mul_eq_zero__3cd939199ef7
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:43:29.103566+00:00
-- url     : https://prove2.me/theorems/11593fa9-7ada-593a-b6c4-f29dd7498912
-- title:
--   P2 M Global Theory Rallis Cusp mul mul mul eq zero  3cd939199ef7: P2 M Global Theory Rallis Cusp mul mul mul eq zero  3cd939199ef7
-- statement:
--   The P2 M Global Theory Rallis Cusp mul mul mul eq zero  3cd939199ef7 construction uses the P2 M Global Theory Rallis Cusp mul mul mul eq zero  3cd939199ef7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LagrangianStabilizerNormalizesFrameUnipotent.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LagrangianStabilizerNormalizesFrameUnipotent.lean#L53-L56

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_22.hex_45.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWeilDatumOOneOfRankZero
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_99.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ActEquivSymmApply
import Definitions.hex_b4.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LagrangianStabilizerNormalizesFrameUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
noncomputable section
open GlobalTheory GlobalTheory.RallisCusp
open GlobalTheory.MixModel
variable {D : D7}

theorem P2M_GlobalTheory_RallisCusp_mul_mul_mul_eq_zero__3cd939199ef7 {R : Type} [CommRing R] {n s : ℕ} (C C' m : Matrix (Fin n) (Fin n) R)
    (K : Matrix (Fin s) (Fin n) R) (A' : Matrix (Fin s) (Fin s) R) (h : K * C = A' * K) (h0 : K * m = 0) :
    K * (C * m * C') = 0 := by sorry

alias «GlobalTheory».«RallisCusp».«mul_mul_mul_eq_zero'» := P2M_GlobalTheory_RallisCusp_mul_mul_mul_eq_zero__3cd939199ef7
