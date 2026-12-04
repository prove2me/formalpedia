-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.locBasis_of_isBasisAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:58:35.945481+00:00
-- url     : https://prove2.me/submissions/f38963e2-8ddb-4b26-90ca-6c583303ab70

import Definitions.hex_1c.hex_81.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ThirdLinkOfArchimedean
import Definitions.hex_a2.hex_53.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BcBasisApply
import Mathlib
import Definitions.hex_f5.hex_e4.Def_Formalism_LocalToGlobal_Columns_FockNormSubstitutionBound
import Definitions.hex_43.hex_4e.Def_Formalism_LocalToGlobal_Columns_TwistedLocalisationComparable
import Definitions.hex_a9.hex_3b.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_CoeffMemOfIntSpanAt
import Theorems.hex_cd.hex_23.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_mem_localization_map_equiv
import Theorems.hex_61.hex_7f.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_colLat_eq_map
import Theorems.hex_6f.hex_c6.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_mem_localization_iff_localizationAtPlace
import Theorems.hex_74.hex_c4.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_mem_localization_latticeOf_iff
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.HN Formalism.MainNotions.flipTwoThree Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Col Formalism.BasicNotions.SkeletonIndexLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word} (CV : ColVal D u)
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (c : (D.mem u).C.cls 0) (τ : D.what₂.Tau) (w : D.what₂.places.Pl) (B : GL (Fin (D.R.N 0)) D.what₂.LL)
    (hB : IsBasisAt (D.plEq w) (MQ CV c τ) B) :
    LocBasis D w (CV.Q c τ) (CV.eQ c τ) (B : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.what₂.LL) := by
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).mp B.isUnit, ?_⟩
  ext x
  rw [← mem_localization_iff_localizationAtPlace, ← mem_localization_latticeOf_iff D w,
    ← mem_localization_map_equiv (D.plEq w).asIdeal (crdQ CV c τ) (CV.Q c τ).L x,
    ← mem_localization_map_equiv (D.plEq w).asIdeal (crdQ CV c τ)
      (latOf (K := D.what₂.LL) fun a : Fin (D.R.N 0) =>
        ∑ i, (B : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.what₂.LL) i a • (CV.Q c τ).b ((CV.eQ c τ).symm i)) x,
    ← colLat_eq_map CV c τ B]
  change crdQ CV c τ x ∈ localization₂ (D.plEq w).asIdeal (MQ CV c τ) ↔ _
  rw [hB]
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
