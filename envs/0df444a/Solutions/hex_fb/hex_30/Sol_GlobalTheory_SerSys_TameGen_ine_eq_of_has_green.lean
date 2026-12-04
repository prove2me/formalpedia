-- Prove2me | solution 1 for GlobalTheory.SerSys.TameGen.ine_eq_of_has_green
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:20:28.184615+00:00
-- url     : https://prove2.me/submissions/b4f1bd5c-0055-4c9a-b46d-ee821e524b3a

import Mathlib
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_39.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BlockTriangularOfSubOne
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemChainVecsDet
import Definitions.hex_5d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LabelEqOfSuppAdds
import Definitions.hex_5c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesEqProdOfParabolicInductionChainStatement
import Definitions.hex_4a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrincipalCongruenceFixedVectorsLeSmoothVectors
import Theorems.hex_d4.hex_54.Thm_GlobalTheory_SerSys_TameGen_ine_eq_of_has
import Theorems.hex_91.hex_90.Thm_GlobalTheory_SerSys_TameGen_pinned_of_green
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SerSys GlobalTheory.SerSys.TameGen
open Polynomial GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.GLp.Supp CategoryTheory
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.SerSys.TameGen
theorem _root_.solution (S : Sys g) (L : LabelDatum g) (LP : Type) (ine : LP → ℂ[X]) (rec : GLRep g → LP)
    (h1 : SupportCompat ine rec) (h2 : DepthZeroCuspidal g) (hG : Green) (hT : TameParam L ine rec)
    (hS : LabelsCusp S L) (π : GLRep g) (hπ : IsIrrRep π.2.ρ) (hs : PRep.IsSmooth π.2.ρ) (f : (ZMod g)[X])
    (h : Has S π.2.ρ f) : ine (rec π) = ((Formalism.CyclotomicNorms.rootsBar f).map fun x => X - C (L.teich x)).prod :=
  ine_eq_of_has g S L.teich LP ine rec h1 h2 (pinned_of_green S L ine rec hG hT hS) π hπ hs f h
end GlobalTheory.SerSys.TameGen
