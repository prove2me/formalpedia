-- Prove2me | solution 2 for GlobalTheory.FormalOrigin.Extend.pdZ_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:52:45.525284+00:00
-- url     : https://prove2.me/submissions/db177b3f-88e3-42c6-a0e9-9132682984eb

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_b4.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationTaylorPowerSeriesOfDerivationsKill
import Definitions.hex_b2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorIsRingHom
import Definitions.hex_e5.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfForallMemFilt
import Definitions.hex_56.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoeffwiseDerivationMvPowerSeriesStatement
import Definitions.hex_cc.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSolveMvPowerSeriesMatrixIdentityConstStatement
import Definitions.hex_64.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSingleDerivationTaylorPowerSeriesStatement
import Definitions.hex_3c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPowerSeriesDegreeAdicFiltrationMulLeStatement
import Definitions.hex_fc.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoordinatePolynomialSubMemMaximalIdealPowStatement
import Definitions.hex_78.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationExtendsTaylorPowerSeriesRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.FormalOrigin GlobalTheory.FormalOrigin.Extend
open GlobalTheory GlobalTheory.FormalOrigin GlobalTheory.FormalOrigin.Extend
theorem solution {σ R : Type} [CommRing R] (j : σ) (F : MvPowerSeries σ R) :
    pdZ j F = MvPowerSeries.pderiv R j F := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold pdZ; try unfold MvPowerSeries.pderiv; first | rfl | simp_all | ring | omega | grind | aesop)
