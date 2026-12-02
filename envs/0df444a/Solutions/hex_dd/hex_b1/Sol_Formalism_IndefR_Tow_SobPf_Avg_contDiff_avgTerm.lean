-- Prove2me | solution 1 for Formalism.IndefR.Tow.SobPf.Avg.contDiff_avgTerm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:24:22.45343+00:00
-- url     : https://prove2.me/submissions/a6bf7a43-118f-4976-ad5c-775e8ad180ef

import Definitions.hex_f2.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_IsUnitDetOfCartan
import Definitions.hex_6d.hex_b9.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_PdsEqIteratedFDeriv
import Theorems.hex_0e.hex_5d.Thm_Formalism_IndefR_Tow_SobPf_Avg_append_mem_lieG
import Theorems.hex_96.hex_09.Thm_Formalism_IndefR_Tow_SobPf_Avg_avgTerm_eq
import Theorems.hex_09.hex_f8.Thm_Formalism_IndefR_Tow_SobPf_Avg_contDiff_orbit
import Theorems.hex_3b.hex_01.Thm_Formalism_IndefR_Tow_SobPf_Avg_conj_mem_lieG
import Theorems.hex_a2.hex_19.Thm_Formalism_IndefR_Tow_SobPf_oneProd_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult
  MeasureTheory Matrix Filter Topology
open scoped ContDiff ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.SobPf Formalism.IndefR.Tow.SobPf.Avg
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {G : Matrix (Fin n) (Fin n) ℂ} {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {w : H}
  (p : (Fin n → Fin n → ℂ) → ℂ)
variable {p}
namespace Formalism.IndefR.Tow.SobPf.Avg
theorem _root_.solution (hG : IsUnit G.det) (hπ : IsGRep G π) (hw : SmoothVec (lieG G) π w) {d : ℕ}
    {Xs : Fin d → Matrix (Fin n) (Fin n) ℂ} (hXs : ∀ i, Xs i ∈ lieG G) {k : Fin n → Fin n → ℂ}
    (hk : Matrix.of k ∈ Formalism.QuantumDeterminants.UH G) : ContDiff ℝ ∞ fun t => avgTerm π p w Xs t k := by
  have hk' : Matrix.of k = Matrix.of k * oneProd (fun i : Fin 0 => (i.elim0 : Matrix (Fin n) (Fin n) ℂ)) 0 := by
    rw [oneProd_zero, mul_one]
  have hY0 : ∀ i : Fin 0, (fun i : Fin 0 => (i.elim0 : Matrix (Fin n) (Fin n) ℂ)) i ∈ lieG G :=
    fun i => i.elim0
  have hF := contDiff_orbit hw (append_mem_lieG (fun i => conj_mem_lieG hG hk (hXs i)) hY0)
  have hfun : (fun t => avgTerm π p w Xs t k) = fun t =>
      (p k • (π (Matrix.of k)).restrictScalars ℝ)
        (π (oneProd (Fin.append (fun i => (Matrix.of k)⁻¹ * Xs i * Matrix.of k)
          (fun i : Fin 0 => (i.elim0 : Matrix (Fin n) (Fin n) ℂ))) (appL d 0 t + Fin.append 0 0)) w) := by
    funext t
    exact avgTerm_eq p hG hπ hw hXs hY0 hk 0 hk' t
  rw [hfun]
  exact (ContinuousLinearMap.contDiff _).comp (hF.comp ((appL d 0).contDiff.add contDiff_const))
end Formalism.IndefR.Tow.SobPf.Avg
