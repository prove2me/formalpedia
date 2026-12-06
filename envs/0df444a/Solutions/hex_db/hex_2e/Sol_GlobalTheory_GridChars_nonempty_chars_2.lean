-- Prove2me | solution 2 for GlobalTheory.GridChars.nonempty_chars
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T18:47:45.349617+00:00
-- url     : https://prove2.me/submissions/1540a08e-87d5-467f-a930-b38be1a617f2

import Mathlib
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BasePlaceNotMemChiGridBadPlaces
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_73.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHeckeCharTrivOnRealSubfieldInfinityType
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_7c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCmAdeleUnitCharacterReadingHeckeChar
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_54.hex_e7.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_ResidueEisenstein
import Definitions.hex_8c.hex_62.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_WAddOneLtOfDvd
import Definitions.hex_27.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeOfMemChiGridBadPlaces
import Theorems.hex_46.hex_2a.Thm_GlobalTheory_GridChars_natCast_mem_under
import Theorems.hex_14.hex_eb.Thm_GlobalTheory_GridChars_exists_one
import Theorems.hex_ae.hex_16.Thm_GlobalTheory_CharTransport_exists_chrEq
import Theorems.hex_6e.hex_a6.Thm_GlobalTheory_ChiGrid_S1_mem_OmF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GridChars
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links GlobalTheory.ChiGrid
open IsDedekindDomain NumberField Formalism.L2.Host GlobalTheory.Mem.Chr
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.GridChars
theorem _root_.solution : ∀ (D : D7) (T : Type) (L : LevCh D T) (P : Places L) (C : ℝ), P.v0 ∉ S1 D →
    Nonempty (Chars P C) := by
  intro D T L P C h0
  choose χ hu ht hi hunr h1 h2 using fun i : ℕ => exists_one D T L P h0 fun τ => cen D C τ i
  choose c hc using fun i => GlobalTheory.CharTransport.exists_chrEq D (χ i) (hu i)
  refine ⟨⟨χ, c, fun i _ _ => hc i, fun i _ _ => ht i, fun i _ _ => hi i, fun i _ _ => hunr i,
    fun i _ _ Q hQ => (h1 i Q hQ).1, fun i _ _ Q hQ => (h1 i Q ((S1_mem_OmF D).2 ?_)).2, fun i _ _ => h2 i⟩⟩
  rcases hQ with h | h
  · exact Or.inr (Or.inr (Or.inl ((natCast_mem_under Q _).2 h)))
  · exact Or.inr (Or.inr (Or.inr ((natCast_mem_under Q _).2 h)))
end GlobalTheory.GridChars
