-- Prove2me | Theorems.hex_1a.hex_ef.Thm_P2M_GlobalTheory_CovTop_VolUp_MassLow_perm_conj__887da32a9dd8
-- name    : P2M_GlobalTheory_CovTop_VolUp_MassLow_perm_conj__887da32a9dd8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:14:59.551831+00:00
-- url     : https://prove2.me/theorems/1aef3347-ee10-53b6-998b-1a6b1170d47f
-- title:
--   P2 M Global Theory Cov Top Vol Up Mass Low perm conj  887da32a9dd8: P2 M Global Theory Cov Top Vol Up Mass Low perm conj  887da32a9dd8
-- statement:
--   The P2 M Global Theory Cov Top Vol Up Mass Low perm conj  887da32a9dd8 construction uses the P2 M Global Theory Cov Top Vol Up Mass Low perm conj  887da32a9dd8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanMassProductLowerBoundUnitaryPq.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanMassProductLowerBoundUnitaryPq.lean#L18-L21

import Mathlib
import Definitions.hex_cd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PermMMulTranspose
import Definitions.hex_e1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianHaarIndependentOfOrthonormalFrame
import Definitions.hex_a5.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalCongruenceConjMemArithmeticGroup
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_dc.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyCompactSecondCountableBorelCountable
import Definitions.hex_31.hex_9c.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_MuCardLeTwo
import Definitions.hex_01.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryGroupMeasureDecomposition
import Definitions.hex_ea.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeMeasureUnitaryDetOneFactorNearIdentityStatement
import Definitions.hex_d1.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianHaarFrameBallLeStatement
import Definitions.hex_9d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanMassProductLowerBoundUnitaryPq
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.CovTop.VolUp
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.StandardLattice Formalism.IndefR.Lev Formalism.IndefR.Datum GlobalTheory.AdelicScalar
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CovTop GlobalTheory.CovTop.VolUp GlobalTheory.CovTop.VolUp.MassLow

theorem P2M_GlobalTheory_CovTop_VolUp_MassLow_perm_conj__887da32a9dd8 {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ} (e : ι ≃ Fin r) (M : Matrix (Fin r) (Fin r) ℂ) :
    permM e * M * (permM e)ᵀ = M.submatrix e e := by sorry

alias «GlobalTheory».«CovTop».«VolUp».«MassLow».«perm_conj'» := P2M_GlobalTheory_CovTop_VolUp_MassLow_perm_conj__887da32a9dd8
