-- Prove2me | solution 1 for GlobalTheory.ArchFam.at_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:01:14.012154+00:00
-- url     : https://prove2.me/submissions/bca74527-52c2-4c4c-8da5-5c44d2c103e0

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionUnitaryCompactStatement
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_4d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRealAdEqZero
import Definitions.hex_f3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActsRhoOfAtInf
import Definitions.hex_a2.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAdmissibleFiniteFactorArchimedeanSchwartzStatement
import Definitions.hex_2c.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ArchimedeanLineIntertwinesRealSchrodinger
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open GlobalTheory.ArchUniq MeasureTheory
open scoped SchwartzMap Classical
noncomputable section
open GlobalTheory GlobalTheory.ArchFam
open scoped Matrix
variable {F : Type} [Field F] [NumberField F]
variable {E : Type} [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
namespace GlobalTheory.ArchFam
theorem _root_.solution {w : Matrix (Fin n) (Fin d) (AE F E)} (hw : At (evI F) w) (m : Matrix (Fin d) (Fin d) (AE F E)) :
    At (evI F) (w * m) := by
  intro u hu
  rw [← Matrix.smul_mul, hw u hu, Matrix.zero_mul]
end GlobalTheory.ArchFam
