-- Prove2me | solution 1 for GlobalTheory.FockBasis.dRho_smul_dir
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:17:32.018666+00:00
-- url     : https://prove2.me/submissions/56c1f22b-6dc5-44cd-a204-68014fc9d829

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Definitions.hex_cc.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorsInjectiveNonzeroVacuum
import Definitions.hex_04.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_APlusComm
import Definitions.hex_8f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorChangeOrthonormalBasesSubst
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_80.hex_c0.Thm_GlobalTheory_FockSubst_dRho_laws
import Theorems.hex_b1.hex_a9.Thm_GlobalTheory_Ker_HeisDeriv_dRho_laws


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.JointHarm
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FockBasis
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {S T : HSp D}
  (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ) (τ : D.what₂.Tau) (s : Matrix (Fin T.rank) (Fin T.rank) ℂ)
  {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f)
include hψ hθ hf
namespace GlobalTheory.FockBasis
theorem _root_.solution (c : ℂ) (z : Matrix (Fin T.rank) (Fin S.rank) ℂ) :
    Datum.dRho (heisO ψ S T) θ τ (c • z) f =
      (c.re : ℂ) • Datum.dRho (heisO ψ S T) θ τ z f + (c.im : ℂ) • Datum.dRho (heisO ψ S T) θ τ (Complex.I • z) f := by
  have e : c • z = (c.re : ℂ) • z + (c.im : ℂ) • (Complex.I • z) := by
    rw [smul_smul, ← add_smul, Complex.re_add_im]
  rw [e, (GlobalTheory.FockSubst.dRho_laws hψ hθ hf τ _).2.2.1, (GlobalTheory.FockSubst.dRho_laws hψ hθ hf τ _).2.2.2.1,
    (GlobalTheory.FockSubst.dRho_laws hψ hθ hf τ _).2.2.2.1]
end GlobalTheory.FockBasis
