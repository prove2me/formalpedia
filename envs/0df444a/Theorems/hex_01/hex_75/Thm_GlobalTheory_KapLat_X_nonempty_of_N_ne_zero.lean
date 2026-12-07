-- Prove2me | Theorems.hex_01.hex_75.Thm_GlobalTheory_KapLat_X_nonempty_of_N_ne_zero
-- name    : GlobalTheory.KapLat.X_nonempty_of_N_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:42:08.529225+00:00
-- url     : https://prove2.me/theorems/0175f9cf-b2c7-5d3e-8817-17c35e828c63
-- title:
--   Kap Lat: X nonempty of N ne zero
-- statement:
--   The Kap Lat construction uses the X nonempty of N ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryModelOfSelfDualLatticeCountNeZero.lean#L88-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryModelOfSelfDualLatticeCountNeZero.lean#L88-L98

import Mathlib
import Definitions.hex_31.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjRelEquiv
import Definitions.hex_e7.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ValIrreducible
import Definitions.hex_b1.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedIntegralUnitEqNormUnramifiedStatement
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLatticeOrthogonalUnitNormExtensionStatement
import Definitions.hex_34.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHermitianModelOfOrthonormalBasisStatement
import Definitions.hex_d0.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryModelOfSelfDualLatticeCountNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT GlobalTheory.KapLat
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.KapLat

theorem GlobalTheory.KapLat.X_nonempty_of_N_ne_zero {K : GlobalTheory.UnitLemma.UQ} (B : GlobalTheory.UnitLemma.InvAlg K) (x : B.A) (hN : B.N x ≠ 0) :
    (B.X x).Nonempty := by sorry
