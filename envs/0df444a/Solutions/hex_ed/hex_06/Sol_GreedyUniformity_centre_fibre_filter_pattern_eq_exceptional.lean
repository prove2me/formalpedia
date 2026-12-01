-- Prove2me | solution 1 for GreedyUniformity.centre_fibre_filter_pattern_eq_exceptional
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:16:14.673803+00:00
-- url     : https://prove2.me/submissions/da0c9751-051d-45b4-8859-bb97f6ac5088

module
public import Definitions.hex_25.hex_38.Def_GreedyUniformity_MixedSpiderExceptional
public import Definitions.hex_80.hex_2e.Def_GreedyUniformity_MixedSpiderFibreCount
public import Theorems.hex_f9.hex_3e.Thm_GreedyUniformity_mixedSpiderCenterOrderCertificate_iff_firstRelevant
public import Theorems.hex_da.hex_91.Thm_GreedyUniformity_fibre_mem_iff
public import Theorems.hex_f7.hex_2c.Thm_GreedyUniformity_greedyOutput_mixedSpiderCenter_iff
public import Theorems.hex_d9.hex_4c.Thm_GreedyUniformity_mem_mixedSpiderExceptionalOrders_iff


set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
variable {k l : ℕ}
namespace GreedyUniformity
theorem _root_.solution
    (S : Finset (Fin k)) :
    (fibre (mixedSpider k l) (mixedSpiderCenterSet k l)).filter
        (fun order => mixedSpiderArmPattern order = S) =
      mixedSpiderExceptionalOrders (l := l) S := by
  classical
  ext order
  constructor
  · intro h
    rcases Finset.mem_filter.1 h with ⟨hfib, hpat⟩
    rcases (fibre_mem_iff _ _ _).1 hfib with ⟨horder, hout⟩
    have hcert :
        MixedSpiderCenterOrderCertificate order :=
      (greedyOutput_mixedSpiderCenter_iff horder).1 hout
    have hfirst :=
      (mixedSpiderCenterOrderCertificate_iff_firstRelevant S horder hpat).1
        hcert
    exact (mem_mixedSpiderExceptionalOrders_iff).2
      ⟨horder, hfirst, hpat⟩
  · intro hexc
    rcases (mem_mixedSpiderExceptionalOrders_iff).1 hexc with
      ⟨horder, hfirst, hpat⟩
    have hcert :
        MixedSpiderCenterOrderCertificate order :=
      (mixedSpiderCenterOrderCertificate_iff_firstRelevant S horder hpat).2
        hfirst
    apply Finset.mem_filter.2
    refine ⟨?_, hpat⟩
    apply (fibre_mem_iff _ _ _).2
    refine ⟨horder, ?_⟩
    exact (greedyOutput_mixedSpiderCenter_iff horder).2 hcert
end GreedyUniformity
