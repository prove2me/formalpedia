-- Prove2me | solution 1 for GlobalTheory.T.eigenbasis_equation_data_prime_power
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:46:03.460038+00:00
-- url     : https://prove2.me/submissions/643918a3-9deb-476a-a3ef-15fa888b779d

import Mathlib
import Definitions.hex_20.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenbasisEquationDataPrimePower
import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_54.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenbasisEquationDataPrimePowerStatement
import Theorems.hex_ab.hex_c3.Thm_GlobalTheory_ConstLatRel_relData_of_eqData
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] {Y : Var F} {C : CxSt F} {g : ℕ} {E : Type} [Field E] [NumberField E]
    (A A' : Fin g → Adl C Y) (β : Fin g → (E →+* F)) (sh : (E →+* F) → ℝ)
    (ρ : 𝓞 E →+* Matrix (Fin (g + g)) (Fin (g + g)) ℤ) (J : Matrix (Fin (g + g)) (Fin (g + g)) ℤ) (p n : ℕ)
    (P Q : Matrix (Fin (g + g)) (Fin (g + g)) F), p.Prime → n ≠ 0 → IsUnit J.det → EigBasis ρ J sh p n P Q →
    (∀ k, EqData A A' β sh ρ J p k) → ∀ k, RelData A A' p n k := by
  first | exact @GlobalTheory.ConstLatRel.relData_of_eqData | exact GlobalTheory.ConstLatRel.relData_of_eqData | (intros; apply GlobalTheory.ConstLatRel.relData_of_eqData <;> assumption)
end _root_.GlobalTheory.T
