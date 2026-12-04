-- Prove2me | solution 1 for Formalism.L2.Col.oneCoset_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:30:50.311629+00:00
-- url     : https://prove2.me/submissions/b3cfd3a5-1c6f-4eb7-ac55-ba8e957dae5c

import Definitions.hex_e9.hex_9b.Def_Formalism_LocalToGlobal_Columns_ChainOne
import Definitions.hex_7d.hex_fd.Def_Formalism_LocalToGlobal_Columns_ChainInstS
import Definitions.hex_89.hex_bf.Def_Formalism_LocalToGlobal_Columns_ChainOneB
import Theorems.hex_19.hex_93.Thm_Formalism_L2_Col_ocbPsiC_ne
import Theorems.hex_a4.hex_ab.Thm_Formalism_L2_Col_ocbRanks_step
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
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
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
variable {Ch sel mu cst}
namespace Formalism.L2.Col
theorem _root_.solution (σ : X.K →+* ℂ) {m2 : ℕ} (hB : OcbBase Ch sel mu cst m2) (hQ : ∀ P : rowSG Pr sel mu, P.1 ∈ Pr.vGs)
    (c1 : ResidueFieldUnfoldingSupport) (b2 : ReductionExistsInLatticeStabilizer Ch sel mu cst σ m2) (b3 : LiftFromResidueParabolicProduct Ch sel mu cst m2) :
    ∀ i, i < m2 → ∀ hh : rowSG Pr sel mu → AutY X R (i + 1),
      (∀ P : rowSG Pr sel mu, P.1 ∈ Pr.vGs → hh P ∈ stabL X.E _ (lamYat (Pr := Pr) (i + 1) P.1)) →
      (∀ P, FiniteSumNonzeroLargeDepth Ch sel mu cst i P 1 (hh P)) → ∀ P, SameDC (Pr := Pr) cst.sharp (i + 1) P.1 1 (hh P) := by
  intro i hi hh hs H P
  obtain ⟨⟨hbar, hred⟩, hiff⟩ := b2 hB i hi P (hQ P) (hh P) (hs P (hQ P))
  have hin : ocbInAt R i P.1 hbar :=
    @c1 (𝓞 X.E ⧸ P.1.asIdeal) (resField P.1) (resFintype P.1) (ocbPsiC Ch σ P.1) (ocbChiC Ch σ P.1) R.k R.m R.t (i + 1) (R.N i)
      (cOf R (i + 1)) (R.N (i + 1)) (ocbPsiC_ne hB.hCh σ (hQ P)) (ocbRanks_step hB.hm hi) hbar ((hiff hbar hred).1 (H P))
  exact b3 hB i hi P (hQ P) (hh P) (hs P (hQ P)) hbar hred hin
end Formalism.L2.Col
