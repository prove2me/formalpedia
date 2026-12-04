-- Prove2me | solution 1 for GlobalTheory.RatTrace.chiLat_mul_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:59:11.474691+00:00
-- url     : https://prove2.me/submissions/6fecc583-b911-4dd2-b98f-0ffad80c2dba

import Mathlib
import Definitions.hex_39.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHalfIdem
import Definitions.hex_a7.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianPoincareSeriesThetaVacuumStatement
import Definitions.hex_bd.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldPoincareSeriesLatticeFourierStatement
import Definitions.hex_0e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ApplyAddInfRat
import Definitions.hex_91.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HomSymplecticHalfFormAlgebraicLawsContinuous
import Definitions.hex_e7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteRationalPointsCompletedLattice
import Definitions.hex_90.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalIsometryVacuumScalarGaussSumIntegral
import Theorems.hex_3a.hex_ec.Thm_GlobalTheory_RatTrace_beta_fin
import Theorems.hex_30.hex_6f.Thm_GlobalTheory_RatTrace_act_finRat
import Theorems.hex_cd.hex_26.Thm_GlobalTheory_RatTrace_phase_identity
import Theorems.hex_39.hex_e2.Thm_GlobalTheory_RatTrace_gamQ_eq
import Theorems.hex_d2.hex_9d.Thm_GlobalTheory_FinWeilO_cA_intA
import Theorems.hex_18.hex_63.Thm_GlobalTheory_LatNhds_actO_smul
import Theorems.hex_8e.hex_e6.Thm_GlobalTheory_RatAut_mem_latQ
import Theorems.hex_e0.hex_3a.Thm_GlobalTheory_T_symplecticForm_unitaryPairAction


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.WeilParts GlobalTheory.FinWeil GlobalTheory.FinWeilO GlobalTheory.FockCompare GlobalTheory.VacUnique GlobalTheory.RatAut
open scoped TensorProduct Kronecker ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RatTrace
open GlobalTheory.SplitScalar
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
variable {g : GA D S} {h : GA D T} {a : Matrix (Fin S.rank) (Fin S.rank) D.host.E}
  {b : Matrix (Fin T.rank) (Fin T.rank) D.host.E} (hg : Formalism.L2.Theta.mt S g = a.map (incA D))
  (hh : Formalism.L2.Theta.mt T h⁻¹ = b.map (incA D))
include hg hh
namespace GlobalTheory.RatTrace
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (hσ : Chart θ σ) (LS : Set (Fin S.rank → D.host.E))
    (LT : Set (Fin T.rank → D.host.E)) {w : 𝓞 D.host.E} (hw : w + GlobalTheory.FinWeil.sgO D w = 1)
    (y : Matrix (Fin T.rank) (Fin S.rank) D.host.E) :
    chiLat ψ S T LS LT w (ratW T S (b * y * a - y)) = gaussQ ψ S T LS LT w a b y *
      Complex.exp (-(Real.pi * Complex.I) * (omO S T (infRat S T (b * y * a)) (infRat S T y) : ℝ)) := by
  unfold chiLat gaussQ
  rw [← finRat_eq]
  by_cases hy : b * y * a - y ∈ latQ S T LS LT
  · rw [if_pos hy, if_pos (mem_latQ.1 hy)]
    have e : finRat S T (b * y * a - y) + finRat S T y = finRat S T (b * y * a) := by
      rw [← map_add, sub_add_cancel]
    have h1 := phase_identity (W := intA D w) (by rw [cA_intA, ← RingHom.map_add, hw, RingHom.map_one])
      (finRat S T (b * y * a - y)) (finRat S T y)
      (by rw [e, ← act_finRat hg hh, ← actO_smul, symplOH, symplOH, GlobalTheory.T.symplecticForm_unitaryPairAction])
    have h2 : gamQ ψ S T (GlobalTheory.FinWeil.sgO D w • (b * y * a - y)) y =
        ψ (symplO S T (cA D (intA D w) • finRat S T (b * y * a - y)) (finRat S T y)) := by
      rw [gamQ_eq, map_smul, cA_intA]
      rfl
    rw [h2, ← h1, e, AddChar.map_add_eq_mul, mul_assoc, beta_fin hψ hσ, mul_one]
  · rw [if_neg hy, if_neg (fun h => hy (mem_latQ.2 h)), zero_mul]
end GlobalTheory.RatTrace
