-- Prove2me | solution 1 for PositivityTheory.PfBern.Frob.frobeniusReciprocity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:03:10.14035+00:00
-- url     : https://prove2.me/submissions/28caa41e-3e92-4d72-871d-7ecd8f01af75

import Mathlib
import Definitions.hex_1c.hex_72.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_FrobeniusReciprocity_TrivSymmApply
import Definitions.hex_12.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsContinuousSectionQuotientStatement
import Definitions.hex_34.hex_07.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_FrobeniusReciprocity_HaarDistr
import Definitions.hex_15.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSchwartzBruhatCharacterIntegralOneStatement
import Definitions.hex_b3.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnimodularHaarRightInvariantStatement
import Definitions.hex_62.hex_61.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_FrobeniusReciprocity_FrobProof
import Theorems.hex_d0.hex_a1.Thm_PositivityTheory_PfBern_Frob_FrMap_injective
import Theorems.hex_8e.hex_38.Thm_PositivityTheory_PfBern_Frob_FrMap_surjective
import Theorems.hex_3a.hex_50.Thm_PositivityTheory_PfBern_Frob_supportedIn_FrMap
import Theorems.hex_34.hex_df.Thm_GlobalTheory_T_exists_continuous_section_quotient
import Theorems.hex_11.hex_f9.Thm_GlobalTheory_T_exists_schwartzBruhat_character_integral_one
import Theorems.hex_5c.hex_3f.Thm_PositivityTheory_PfBern_Frob_eq_fap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Set MeasureTheory MeasureTheory.Measure GlobalTheory.SplitWeil
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.Frob
namespace PositivityTheory.PfBern.Frob
theorem _root_.solution : FrobeniusReciprocity := by
  intro G _ _ _ _ _ _ _ _ _ H _ hH uG uH X _ _ _ _ _ _ p hpc hp χ hχ μG _ μH _
  haveI : IsClosed (H : Set G) := hH
  haveI : LocallyCompactSpace (Fib p) := by
    have hc : IsClosed {x : X | p x = ((1 : G) : G ⧸ H)} :=
      (isClosed_singleton (x := ((1 : G) : G ⧸ H))).preimage hpc
    exact hc.locallyCompactSpace
  obtain ⟨s, hs, hsec⟩ := GlobalTheory.T.exists_continuous_section_quotient G H hH
  let σ : Sec H := ⟨s, hs, hsec⟩
  obtain ⟨α0, hα0⟩ := GlobalTheory.T.exists_schwartzBruhat_character_integral_one G μG χ hχ
  let Fr := LinearEquiv.ofBijective (FrMap hp σ hpc μH μG χ uG uH hχ α0 hα0)
    ⟨FrMap_injective hp σ hpc μH μG χ uG uH hχ α0 hα0,
      FrMap_surjective hp σ hpc μH μG χ uG uH hχ α0 hα0⟩
  refine ⟨Fr, ?_, ?_⟩
  · intro ξ C _ hC
    exact supportedIn_FrMap hp σ hpc μH μG χ uG uH hχ α0 hα0 ξ C hC
  · intro ξ α φ f hf
    rw [eq_fap hp σ hpc μH α φ f hf]
    exact eval_fap hp σ hpc μH μG χ hχ ξ α0 hα0 α φ
end PositivityTheory.PfBern.Frob
