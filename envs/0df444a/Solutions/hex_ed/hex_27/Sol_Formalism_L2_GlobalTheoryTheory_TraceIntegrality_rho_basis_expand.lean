-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.rho_basis_expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:16:47.283004+00:00
-- url     : https://prove2.me/submissions/1b91492d-37a1-4bfb-8dce-5914ae4dca63

import Mathlib
import Definitions.hex_23.hex_4a.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColInf
import Definitions.hex_54.hex_30.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColSlope
import Theorems.hex_2b.hex_91.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_ZBasis_basis_coe
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain MvPolynomial
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.HN Formalism.BasicNotions.SkeletonIndexLemmas Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions.flipTwoThree Formalism.L2.GlobalTheoryTheory.HLatOps
open Formalism.LFunctionChainParameters.slopeLatticeData (FinPl)
variable {D : D7} {u : D.what₂.Word} (CV : ColVal D u) (hTV : TSpan D.what₂.LL ((D.fm u).lam 0) = VV D.what₂.LL ((D.fm u).lam 0))
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution {ι : Type} [Fintype ι] {n : ℕ} {lam : ι → DomWeight n} (Z : ZBasis lam) (g : ι → GL (Fin n) ℂ) (i : Z.J0) :
    ((rhoK lam g (Z.basis ℂ i) : VV ℂ lam) : Pol ℂ ι n) =
      ∑ k, (LinearMap.toMatrix (Z.basis ℂ) (Z.basis ℂ) (rhoK lam g)) k i • MvPolynomial.map (Int.castRingHom ℂ) (Z.bZ k) := by
  have h := congrArg (Subtype.val) ((Z.basis ℂ).sum_repr (rhoK lam g (Z.basis ℂ i)))
  rw [← h, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Submodule.coe_smul, Z.basis_coe, LinearMap.toMatrix_apply]
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
