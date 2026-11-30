-- Prove2me | solution 1 for LateralTheory.E.EmbedPf.Embed_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:04:12.777797+00:00
-- url     : https://prove2.me/submissions/4e2acc83-6f77-4107-a1d8-e12514642c01

import Definitions.hex_a6.hex_b1.Def_Development_EtaleCohomology_EtaleSheaves_ChowGraphCut
import Definitions.hex_97.hex_05.Def_Development_EtaleCohomology_EtaleSheaves_EtaleEmbedding

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.ChowLCut
open LateralTheory LateralTheory.E LateralTheory.E.EmbedPf
namespace LateralTheory.E.EmbedPf
theorem _root_.solution (hA : AffClosed) (hC : Chart) : LateralTheory.E.ChowGraphCut.Embed := by
  intro A _ X p _ V hV
  obtain ⟨n, e, he, hep⟩ := hA A p V hV
  obtain ⟨P, q, j, hq, hj, hjq⟩ := hC A n
  haveI := hj
  haveI := he
  refine ⟨P, q, j.opensRange, e ≫ j.isoOpensRange.hom, hq, inferInstance, ?_⟩
  rw [Category.assoc, Scheme.Hom.isoOpensRange_hom_ι_assoc, hjq, hep]
end LateralTheory.E.EmbedPf
