-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ratPt_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:03:25.030363+00:00
-- url     : https://prove2.me/submissions/3e181601-134a-4e2d-ba87-149865de04e9

import Mathlib
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_c5.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RegUnitary
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrgCountableField
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Theorems.hex_87.hex_7d.Thm_Formalism_L2_SG_Pf_Vanish2_crd_matOf
import Theorems.hex_de.hex_83.Thm_Formalism_L2_SG_Pf_Vanish2_matOf_mul_inv
import Theorems.hex_5c.hex_91.Thm_Formalism_L2_SG_Pf_Vanish2_matOf_inv_mul
import Theorems.hex_36.hex_3f.Thm_Formalism_L2_SG_Pf_Vanish2_unitary_of_hform
import Theorems.hex_e0.hex_64.Thm_Formalism_L2_SG_Pf_crd_surj
import Theorems.hex_6f.hex_35.Thm_Formalism_L2_SG_PoincareInHH_Cut_hform_crd
import Theorems.hex_0d.hex_1f.Thm_Formalism_L2_SG_TermOp_Vanish_crd_surj
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_44.hex_e7.Thm_Formalism_UG_Final_RatPtsLe


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
open Matrix
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Vanish2
namespace Formalism.L2.SG.Pf
theorem _root_.solution : Formalism.L2.SG.TermOp.Vanish.RatPt := by
  intro D X n hn
  let γ : GL (Fin X.B.I.n) X.B.I.E := ⟨matOf X n, matOf X n⁻¹, matOf_mul_inv X n, matOf_inv_mul X n⟩
  have hγ : γ ∈ Formalism.UG.UJ (starRingEnd X.B.I.E) X.B.I.J := by
    show Formalism.UG.cT (starRingEnd X.B.I.E) (matOf X n) * X.B.I.J * matOf X n = X.B.I.J
    refine unitary_of_hform _ _ _ fun x y => ?_
    obtain ⟨v, rfl⟩ := crd_surj X x
    obtain ⟨w, rfl⟩ := crd_surj X y
    rw [← crd_matOf, ← crd_matOf]
    apply X.ιE.injective
    rw [Formalism.L2.SG.PoincareInHH.Cut.hform_crd, Formalism.L2.SG.PoincareInHH.Cut.hform_crd, hn]
  have hf : Formalism.UG.bc (Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F)) γ ∈
      Formalism.UG.UPts X.B.I.cm.sig X.B.I.J (Af X.B.I.F) :=
    Formalism.UG.Final.RatPtsLe X.B.I.F X.B.I.E (Fin X.B.I.n) X.B.I.cm.sig X.B.I.J (Af X.B.I.F)
      (Subgroup.mem_map_of_mem _ hγ)
  exact ⟨(fun v => rtReal' X.B.I γ hγ v, ⟨_, hf⟩), γ, hγ, fun v => rfl, rfl, crd_matOf X n⟩
end Formalism.L2.SG.Pf
