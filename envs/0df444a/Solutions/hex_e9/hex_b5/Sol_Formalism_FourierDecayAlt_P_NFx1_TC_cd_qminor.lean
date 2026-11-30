-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx1.TC.cd_qminor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T09:41:10.216068+00:00
-- url     : https://prove2.me/submissions/692e3398-7fe1-43f9-8b7e-6f4be41f2a2b

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_f1.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellConjTransposeMulApply
import Definitions.hex_6e.hex_32.Def_Formalism_FormalDegreeBessel_FinalWR
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Theorems.hex_a5.hex_c9.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_cd_top
import Theorems.hex_86.hex_6f.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_cd_foldr
import Theorems.hex_3e.hex_af.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_cd_sum
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Filter Topology
open scoped ContDiff
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx1 Formalism.FourierDecayAlt.P.NFx1.TC
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)}
namespace Formalism.FourierDecayAlt.P.NFx1.TC
theorem _root_.solution {t : ℕ} (a b : Fin t → Fin (mdim k r i)) (u : ℂ) :
    CD k r i (fun f : Mx k r → E => qminorOp (EH k r) (posL k r i ∘ a) (posL k r i ∘ b) u f) := by
  have := cd_sum (E := E) (k := k) (r := r) (i := i) Finset.univ
    (fun σ : Equiv.Perm (Fin t) => ((Equiv.Perm.sign σ : ℤ) : ℂ))
    (fun σ f => (List.ofFn fun l : Fin t => QuantumDeterminants.Top (EH k r) (u - ((l : ℕ) : ℂ)) ((posL k r i ∘ a) (σ l))
      ((posL k r i ∘ b) l)).foldr (fun T h => T h) f)
    (fun σ _ => cd_foldr _ (by
      intro T hT
      rw [List.mem_ofFn] at hT
      obtain ⟨l, rfl⟩ := hT
      exact cd_top _ _ _))
  refine Eq.mp (congrArg (CD k r i) ?_) this
  funext f x
  simp only [qminorOp, Finset.sum_apply, Pi.smul_apply]
end Formalism.FourierDecayAlt.P.NFx1.TC
