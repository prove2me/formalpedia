-- Prove2me | solution 1 for PI.VolSemiDirect.W.Md.phi_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:07:03.457117+00:00
-- url     : https://prove2.me/submissions/cd72a2d8-d808-4d88-aa11-51b6c546b8e3

import Mathlib
import Definitions.hex_c1.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ModDefs
import Definitions.hex_cc.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ReflectionFixesNormal
import Definitions.hex_65.hex_87.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ModUni
import Definitions.hex_c5.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ModComp
import Definitions.hex_0e.hex_66.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_HeisenbergCoordinatesMul
import Theorems.hex_ea.hex_fd.Thm_PI_VolSemiDirect_W_PG_Dat_S_L
import Theorems.hex_55.hex_61.Thm_PI_VolSemiDirect_W_fix_f_of_H
import Theorems.hex_12.hex_ed.Thm_PI_VolSemiDirect_W_heisenberg_le_stabilizer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolSemiDirect PI.VolSemiDirect.W PI.VolSemiDirect.W.Md
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField
open scoped TensorProduct
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R]
  {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E} {r : ℕ} {P : Frame E M r} {T : F}
variable (hσσ : ∀ x, σ (σ x) = x) (hJ : IsHermND σ J) (hP : P.IsStd σ J T) (h2 : (2 : E) ≠ 0)
include hσσ hJ hP h2
namespace PI.VolSemiDirect.W.Md
theorem _root_.solution {h : HA R σ J} (hh : h ∈ Hsub R σ J P) (n n' : FrameUnipotentSubgroup R σ J P)
    (hn : (n' : HA R σ J) = h * n * h⁻¹) :
    wv (phiW hσσ hJ hP n') = (fun a => lin R σ J h (wv (phiW hσσ hJ hP n) a)) ∧
      phiSv hσσ hJ hP n' = phiSv hσσ hJ hP n := by
  have H := datR_hyp (R := R) hσσ hJ hP
  have hS := stabilizer_fixes_frame_and_normal (T := T) (heisenberg_le_stabilizer R σ J P hh)
  have hf : ∀ b, lin R σ J h ((datR R σ J P T).f b) = (datR R σ J P T).f b :=
    fun b => fix_f_of_H hσσ hJ hP hh b
  have hU := uni_lin (T := T) (P := P) h
  have hw : ∀ a, lin R σ J h (wv (phiW hσσ hJ hP n) a) ∈ Wsub R σ J P :=
    fun a => lin_mem_Wsub hh (phiW hσσ hJ hP n a).2
  have hl : lin R σ J (n' : HA R σ J) =
      Lr σ J P T (fun a => lin R σ J h (wv (phiW hσσ hJ hP n) a)) (phiSv hσσ hJ hP n) := by
    refine LinearMap.ext fun v => ?_
    rw [hn, lin_mul, lin_mul, lin_eq_Lr hσσ hJ hP n, Lr, PG.Dat.S_L H hS hf hU, lin_lin_inv, Lr]
    congr 2
    funext a b
    rw [hR_lin]
  exact phi_of_lin hσσ hJ hP n' hw _ hl
end PI.VolSemiDirect.W.Md
