-- Prove2me | solution 1 for GreedyUniformity.greedyOutput_mixedSpiderCenter_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:09:28.270943+00:00
-- url     : https://prove2.me/submissions/6992944a-9330-457b-b429-7ff7ae03d811

module
public import Definitions.hex_86.hex_02.Def_GreedyUniformity_MixedSpiderTuned
public import Definitions.hex_f9.hex_d4.Def_GreedyUniformity_MixedSpiderCertificate
public import Theorems.hex_4a.hex_ba.Thm_GreedyUniformity_priorityCertificate_mixedSpiderCenter_iff
public import Theorems.hex_b5.hex_bf.Thm_GreedyUniformity_priorityCertificate_iff_greedyOutput_eq


set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
variable {k l : ℕ}
namespace GreedyUniformity
theorem _root_.solution
    {order : List (MixedSpiderVertex k l)} (horder : IsVertexOrder order) :
    greedyOutput (mixedSpider k l) order =
        mixedSpiderCenterSet k l ↔
      MixedSpiderCenterOrderCertificate order := by
  rw [← priorityCertificate_iff_greedyOutput_eq (mixedSpider k l) horder]
  exact priorityCertificate_mixedSpiderCenter_iff order
end GreedyUniformity
