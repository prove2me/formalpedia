-- Prove2me | solution 1 for GlobalTheory.T.hasLatticeNormalForm_of_between
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:34:37.141487+00:00
-- url     : https://prove2.me/submissions/6bcd61ec-1685-4284-90fa-63351d3f50b7

import Mathlib
import Definitions.hex_57.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasLatticeNormalFormOfBetween
import Mathlib
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_aa.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasLatticeNormalFormOfBetweenStatement
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_Proof_hasLatticeNormalForm_of_between_nf_of_between


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.QNormal GlobalTheory.Mem.Col2.IdxEx
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Fields) (Pr : Primes X) (R : Ranks) (j : ℕ) (P : HeightOneSpectrum (𝓞 X.E)), P ∉ Pr.vGs → ∀ (h ρ : AutY X R j) (e : Fin (cOf R j) → ℤ) (z : Sp X.E (R.N j)), ρ ∈ Loc.R1 X.E (R.N j) (cOf R j) → Between j P h → (ρ * h) '' {v | IntV P v} = GlobalTheory.IndefiniteRowSideFullHecke.SandwichNormalForm.nfLat P (R.N j) (cOf R j) e z → GlobalTheory.IndefiniteRowSideFullHecke.SandwichNormalForm.NF Pr j P (ρ * h) := by
  first | exact @GlobalTheory.Proof.hasLatticeNormalForm_of_between.nf_of_between | exact GlobalTheory.Proof.hasLatticeNormalForm_of_between.nf_of_between | (intros; apply GlobalTheory.Proof.hasLatticeNormalForm_of_between.nf_of_between <;> assumption)
end _root_.GlobalTheory.T
