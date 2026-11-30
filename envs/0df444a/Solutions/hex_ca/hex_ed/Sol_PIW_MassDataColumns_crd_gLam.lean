-- Prove2me | solution 1 for PIW.MassDataColumns.crd_gLam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:42:14.641231+00:00
-- url     : https://prove2.me/submissions/a38a14ba-7fdd-47ec-ae46-8a88b4359911

import Definitions.hex_a6.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_QtoPInvMulVec
import Definitions.hex_8e.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_SecondProjWeightVectorZero
import Theorems.hex_7d.hex_d1.Thm_PIW_MassDataColumns_crd_osmul
import Theorems.hex_99.hex_d9.Thm_MassDataIdxSteps_imA_span_Bg
import Theorems.hex_46.hex_ee.Thm_PIW_MassDataColumns_crd_add
import Theorems.hex_3a.hex_88.Thm_PIW_MassDataColumns_crd_int_of_lat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain Formalism.FourierDecayAlt.S3 MassDataIdxSteps MassDataIdxStIm MassDataIdxSpl
open scoped Matrix TensorProduct
variable {D : D7}
variable (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)
  (Q : GL (Idx D.R.rS D.R.k) (FpX X p))
namespace PIW.MassDataColumns
theorem _root_.solution (hL : LatBasis X p θ (reindex₂ X p Q)) (v : Fin X.B.I.n → TpX X p) (hv : v ∈ gLam X p)
    (s : Idx D.R.rS D.R.k) :
    ∃ y : p.1.adicCompletionIntegers X.B.I.F, crd X p θ Q v s = ((gOf p : ℕ) : FpX X p) * (y : FpX X p) := by
  have hv' : v ∈ Ideal.span {((gOf p : ℕ) : p.1.adicCompletionIntegers X.B.I.F)} •
      latLoc (E := X.B.I.E) p.1 (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)) := by
    rw [← imA_span_Bg (X := X) p]
    exact hv
  refine Submodule.smul_induction_on hv' ?_ ?_
  · intro r hr m hm
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    obtain ⟨y0, hy0⟩ : ∃ y0 : p.1.adicCompletionIntegers X.B.I.F, (y0 : FpX X p) = crd X p θ Q m s :=
      ⟨⟨_, crd_int_of_lat (hL := hL) (v := m) (hv := hm) (s := s)⟩, rfl⟩
    refine ⟨a * y0, ?_⟩
    rw [crd_osmul, Pi.smul_apply, smul_eq_mul, ← hy0]
    push_cast
    ring
  · rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    rw [crd_add, Pi.add_apply, ha, hb]
    push_cast
    ring
end PIW.MassDataColumns
