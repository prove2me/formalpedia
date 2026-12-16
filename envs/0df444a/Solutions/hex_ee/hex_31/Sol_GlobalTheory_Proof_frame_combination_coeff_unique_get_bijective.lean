-- Prove2me | solution 1 for GlobalTheory.Proof.frame_combination_coeff_unique.get_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:50:13.497546+00:00
-- url     : https://prove2.me/submissions/3db65ca1-d915-421f-9855-afacafbdab45

import Mathlib
import Definitions.hex_96.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsBlockMetricDiagForm
import Definitions.hex_3a.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LetterConjugation
import Definitions.hex_40.hex_b3.Def_Development_AbelianVarietyTheory_Statements_HeightBoundStatement_HTBoundSt
import Definitions.hex_77.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LineModel
import Definitions.hex_14.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameCombinationCoeffUnique
import Theorems.hex_8b.hex_b8.Thm_GlobalTheory_Proof_LetterConjugation_mem_letters
import Theorems.hex_b0.hex_8a.Thm_GlobalTheory_Proof_LetterConjugation_nodup_letters


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.TrueGeo GlobalTheory.Cartier
open Formalism.MainNotions.DIV.Cons (intO)
open ReciprocityTheory.ChartRestriction.G.PullbackSections MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.frame_combination_coeff_unique
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
namespace GlobalTheory.Proof.frame_combination_coeff_unique
theorem _root_.solution (Dw : Datum H) : Function.Bijective (letters Dw).get :=
  ⟨List.nodup_iff_injective_get.1 (LetterConjugation.nodup_letters Dw), fun x => List.get_of_mem (LetterConjugation.mem_letters Dw x)⟩
end GlobalTheory.Proof.frame_combination_coeff_unique
