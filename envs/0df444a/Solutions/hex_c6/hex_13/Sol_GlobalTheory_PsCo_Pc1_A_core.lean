-- Prove2me | solution 1 for GlobalTheory.PsCo.Pc1.A.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:19:54.961143+00:00
-- url     : https://prove2.me/submissions/36ec8c2b-8798-4976-a89c-f28aeed3472f

import Definitions.hex_d9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TCoefMInMMul
import Definitions.hex_51.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PscoTCore
import Definitions.hex_77.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TDualProd
import Definitions.hex_20.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BarMSingle
import Definitions.hex_93.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DMBlockEntries
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DMDetbPEqZero
import Definitions.hex_38.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LambdaCoeffCommutesModeDerivation
import Definitions.hex_42.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LambdaMonomialCoeffDualNumberProductEq
import Definitions.hex_3a.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DMuEqExtDerivation
import Definitions.hex_a2.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuCoeffPartialDerivMuEqSuccMul
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefMPencil
import Mathlib
import Definitions.hex_2a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuPowLambdaProductCoeffMuVariablePencilEmbedding
import Theorems.hex_2b.hex_ce.Thm_GlobalTheory_psco_t_core


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc1 GlobalTheory.PsCo.Pc1.A
namespace GlobalTheory.PsCo.Pc1.A
theorem _root_.solution : ∀ {A : Type} [CommRing A] [Algebra ℂ A] {I : Type} [Fintype I] [DecidableEq I]
    (D : I → Derivation ℂ A A) (dm : Derivation ℂ A A) (J : Ideal A) (Z : Matrix I I A) (u η : I → A) (E μ r : A),
    (∀ x y, dm (Z x y) = D x (u y)) → (∀ w x y, D w (Z x y) = D x (Z w y)) → dm E = 0 →
    (∀ x, D x E + μ * D x r * E - E * ∑ y, Z x y * η y ∈ J) → r = ∑ y, η y * u y →
    dm (E * Z.det) + r * (E * Z.det) -
      ∑ x, (D x (E * ∑ y, Z.adjugate y x * u y) + μ * D x r * (E * ∑ y, Z.adjugate y x * u y)) ∈ J :=
  GlobalTheory.psco_t_core
end GlobalTheory.PsCo.Pc1.A
