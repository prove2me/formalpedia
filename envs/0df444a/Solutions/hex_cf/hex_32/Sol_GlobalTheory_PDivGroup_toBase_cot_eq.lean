-- Prove2me | solution 1 for GlobalTheory.PDivGroup.toBase_cot_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:46:07.704612+00:00
-- url     : https://prove2.me/submissions/12a70d29-d582-4d38-bfd1-061b2ac64685

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_77.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DUnitMemRangeOfMemKerIdeal
import Definitions.hex_77.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBaseChangeFiniteProjectiveReflexive

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv Coalgebra Bialgebra
variable {p : ℕ} {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] (G : PDivGroup p R)
namespace GlobalTheory.PDivGroup
theorem _root_.solution (n : ℕ) (v : Cot R (G.A n)) :
    ((G.toBase R').app n).cot v = G.cotBase n v := by
  obtain ⟨a, rfl⟩ := AugCot.d_surjective _ v
  have h1 := SemiBialgHom.cot_d ((G.toBase R').app n) a
  have h2 := AugCot.mapBase_d (ε := counitAlgHom R (G.A n))
    (ε' := counitAlgHom R' (R' ⊗[R] G.A n))
    (Algebra.TensorProduct.includeRight : G.A n →ₐ[R] R' ⊗[R] G.A n)
    (fun a => (toBaseChange R R' (G.A n)).counit_map a) a
  exact h1.trans h2.symm
end GlobalTheory.PDivGroup
