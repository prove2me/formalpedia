-- Prove2me | solution 1 for Formalism.L2.Col.ciMuq_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:35:02.882782+00:00
-- url     : https://prove2.me/submissions/260c2bf6-146b-4f98-9447-094faef031ac

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X}
namespace Formalism.L2.Col
theorem _root_.solution {m : ℕ} (G : ChGlob X m) (ξ : Chr X.F X.E X.K) {SB : Finset (HeightOneSpectrum (𝓞 X.E))}
    (hval : ∀ (j : Fin m) (w : HeightOneSpectrum (𝓞 X.E)), w ∈ Pr.vGs →
      ∃ y : X.K, G.σ₀ y = ((((G.mu0 j).locK w (ciQU w)) : ℂˣ) : ℂ)⁻¹)
    (i : ℕ) (h : i < m) (P : SB) (hP : P.1 ∈ Pr.vGs) (qu : X.Eˣ) (hqu : (qu : X.E) = (qOf P.1 : X.E)) :
    G.σ₀ (ciMuq G ξ (i + 1) P) =
      (((G.mu0 ⟨i, h⟩).locK P.1 qu : ℂˣ) : ℂ)⁻¹ * G.σ₀ ((((qValC ξ P.1)⁻¹ : X.Kˣ)) : X.K) := by
  have hq0 : (qOf P.1 : X.E) ≠ 0 := by rw [← hqu]; exact qu.ne_zero
  have e : qu = ciQU P.1 := by
    unfold ciQU
    rw [dif_pos hq0]
    exact Units.ext (by rw [Units.val_mk0, hqu])
  have hd : ∃ (hi : i < m) (y : X.K), G.σ₀ y = ((((G.mu0 ⟨i, hi⟩).locK P.1 (ciQU P.1)) : ℂˣ) : ℂ)⁻¹ := ⟨h, hval ⟨i, h⟩ P.1 hP⟩
  unfold ciMuq ciMuqG
  rw [Nat.add_sub_cancel, dif_pos hd, map_mul, hd.choose_spec.choose_spec, e]
end Formalism.L2.Col
