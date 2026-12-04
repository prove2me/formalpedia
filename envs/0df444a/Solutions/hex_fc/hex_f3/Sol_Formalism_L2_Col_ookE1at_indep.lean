-- Prove2me | solution 1 for Formalism.L2.Col.ookE1at_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T03:36:21.084518+00:00
-- url     : https://prove2.me/submissions/04d037e6-0b6e-48da-9de2-fcafe2dcf90c

import Definitions.hex_62.hex_ef.Def_Formalism_LocalToGlobal_Columns_ChainOneOkL
import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Definitions.hex_8f.hex_97.Def_Formalism_LocalToGlobal_Columns_ChainOneOk
import Theorems.hex_84.hex_e1.Thm_Formalism_L2_Col_ookC
import Theorems.hex_bd.hex_ed.Thm_Formalism_L2_Col_ookSupp
import Theorems.hex_6c.hex_9c.Thm_Formalism_L2_Col_ookRedPsi
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_10.hex_08.Thm_Formalism_L2_Col_ciQ_mem
import Theorems.hex_1a.hex_84.Thm_Formalism_L2_Col_ciQ_notMem_sq
import Theorems.hex_c1.hex_ca.Thm_Formalism_L2_Col_firstUnfolding_reduction_independent
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S)
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (c : LocCst X (rowSG Pr sel mu)) (hs : c.sharp = true) {m2 i : ℕ} (hm : R.m = m2 + 2)
    (hi : i < m2) (P : rowSG Pr sel mu) (hP : P.1 ∈ Pr.vGs)
    (hψ : ∀ a, IntAt P.1 a → c.psi P (a / (qOf P.1 : X.E)) = psi0P Ch P.1 (redP P.1 a)) (σ : X.K →+* ℂ) {A' B' : ℕ}
    (hA : R.m ≤ c.A) (hB : 1 ≤ c.B) (hA' : R.m ≤ A') (hB' : 1 ≤ B') :
    E1at Ch sel mu { c with A := A', B := B' } i P 1 1 = E1at Ch sel mu c i P 1 1 := by
  funext xj
  obtain ⟨Ψr, hred⟩ := ookRedPsi Ch sel mu hX hPr c hs hm hi P hP σ
  have hAc : cOf R (i + 1) + 1 ≤ c.A := by unfold cOf; omega
  have hAc' : cOf R (i + 1) + 1 ≤ A' := by unfold cOf; omega
  exact firstUnfolding_reduction_independent (ciQ_mem P.1) (ciQ_notMem_sq hX hPr hP) (ciQOf_prime hPr hP) (ciCard P.1) (ookC hm hi) σ
    (omPhi Ch sel mu c i P 1 1) Ψr (ookSupp Ch sel mu c hs hm hi P hP) hred (c.psi P) (fun u => σ (psi0P Ch P.1 u))
    (fun a ha => by rw [hψ a ha]) hAc hB hAc' hB' xj
end Formalism.L2.Col
