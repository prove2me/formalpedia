-- Prove2me | solution 1 for Formalism.L2.Ker.frsF_smulQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T18:40:36.191269+00:00
-- url     : https://prove2.me/submissions/ae159807-385a-4ac4-95ba-b3d8a16a4717

import Mathlib
import Definitions.hex_f4.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_TopLawQ
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_4d.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MqRowSGUnif
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Theorems.hex_88.hex_92.Thm_Formalism_L2_Ker_frsF_smul
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
  (A : Amb X) (u : Pr.Word) (m2 : ℕ)
open Classical
namespace Formalism.L2.Ker
theorem _root_.solution {j : ℕ} (p : ChPt (R := R) sel mu u j)
    (Λ : LevFam X.E X.K (R.N j) Pr.vGs) (Θ : LevQFam X.E X.K (R.N j) (QE sel (mu : Chr X.F X.E X.K)))
    (g : FrmG Λ Θ) (w : rowSG Pr sel mu) :
    ∃ κ : ↥(GLint X.E (R.N j) w.1), frsF sel mu (g • p) w = g.1.1 * frsF sel mu p w * κ.1 ∧
      (∀ hw : w.1 ∈ Pr.vGs, ∀ x ∈ stdAt X.E (R.N j) w.1, redV w.1 (κ.1 x) =
        (((g.2.1 : GLG X.E (R.N j) Pr.vGs) ⟨w.1, hw⟩)⁻¹ : GL _ _).1.mulVec (redV w.1 x)) ∧
      ∀ hw : w.1 ∉ Pr.vGs, κ = ((g.2.2 : GLQ X.E (R.N j) (QE sel (mu : Chr X.F X.E X.K))) ⟨w.1, (Finset.mem_union.mp w.2).resolve_left hw⟩)⁻¹ := by
  by_cases hw : w.1 ∈ Pr.vGs
  · obtain ⟨κ, h1, h2⟩ := frsF_smul sel mu p Λ Θ g w hw
    exact ⟨κ, h1, fun _ => h2, fun h => absurd hw h⟩
  · refine ⟨((g.2.2 : GLQ X.E (R.N j) (QE sel (mu : Chr X.F X.E X.K))) ⟨w.1, (Finset.mem_union.mp w.2).resolve_left hw⟩)⁻¹, ?_,
      fun h => absurd h hw, fun _ => rfl⟩
    unfold frsF
    rw [dif_neg hw, dif_neg hw]
    rfl
end Formalism.L2.Ker
