-- Prove2me | solution 1 for GlobalTheory.T.basis_generic_extends_sections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T17:39:44.864598+00:00
-- url     : https://prove2.me/submissions/33f4471d-2e4b-4dab-8098-2b3fdddba062

import Mathlib
import Definitions.hex_6a.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BasisGenericExtendsSections
import Definitions.hex_4d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinOfIsPull
import Definitions.hex_f8.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BasisGenericExtendsSectionsStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_1a.hex_6e.Thm_GlobalTheory_TorRef_SpanPos_exists_lin_of_injective
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LN GlobalTheory.TorRef
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (R : Type) [CommRing R] [IsDomain R]
    [IsLocalRing R] (t : SAB H (Sp R)) (_ : PELUnif (maximalIdeal R) t) (N n : ℕ)
    (b : Fin n → LB.Sec (LPow t.G t.PP.L (N : ℤ) (Over.mk (𝟙 (Sp R))))), 1 ≤ N →
    BasisAlong t.G t.PP.L N (toBase (algebraMap R (FractionRing R))) b →
    ∀ (F : Type) [Field F] (ψ : R →+* F), Function.Injective ψ →
    ∀ s : LB.Sec (LPow t.G t.PP.L (N : ℤ) (Over.mk (spMap ψ))), ∃ c, Lin t.G t.PP.L N (toBase ψ) b c s := by
  first | exact @GlobalTheory.TorRef.SpanPos.exists_lin_of_injective | exact GlobalTheory.TorRef.SpanPos.exists_lin_of_injective | (intros; apply GlobalTheory.TorRef.SpanPos.exists_lin_of_injective <;> assumption)
end _root_.GlobalTheory.T
