-- Prove2me | Theorems.hex_0c.hex_c3.Thm_UpperTheory_V_Pr_Thick_th_Ip
-- name    : UpperTheory.V.Pr.Thick.th_Ip
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T21:01:55.137684+00:00
-- url     : https://prove2.me/theorems/0cc3656e-5dc6-5927-b54b-f6866050024f
-- title:
--   Thick: th Ip
-- statement:
--   The Thick construction uses the th Ip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/ThickAlg.lean#L417-L463
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/ThickAlg.lean#L417-L463

import Definitions.hex_09.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_UniversalOrdinaryDeterminantRing
import Definitions.hex_c5.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGmap
import Definitions.hex_8f.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SelfTwistEigenvalues_UnipTorsion
import Definitions.hex_8d.hex_8e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IrreducibleSpans_Burnside
import Definitions.hex_4a.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ThickAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Matrix Polynomial UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.W UpperTheory.V.CA
open UpperTheory UpperTheory.V UpperTheory.V.Pr UpperTheory.V.Pr.Thick
variable {l : ℕ} [Fact l.Prime] {G : GFrame l} {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O] {n : ℕ}
  {r : Resid G O n} (B : UniversalOrdinaryDeterminantRing r) {Q : Type} [CommRing Q] [IsLocalRing Q]

theorem UpperTheory.V.Pr.Thick.th_Ip {u : G.St} {g : G.G₀} (hg : g ∈ r.Ip u) {f : B.B →+* Q}
    (hf : ∀ a ∈ maximalIdeal B.B, f a ∈ maximalIdeal Q) {σ : G.G₀ →* Matrix (Fin n) (Fin n) Q}
    (h : B.u.D.map f = GDet.ofRep σ) {m : ℕ} (hm : IsUnit (m : Q)) (y : MonoidAlgebra B.B G.G₀)
    (hy : y = MonoidAlgebra.single g 1 ∨ y = G.star O B.B n (MonoidAlgebra.single g 1)) (h1 : th f σ y ^ m = 1) :
    th f σ (y - 1) = 0 := by sorry
