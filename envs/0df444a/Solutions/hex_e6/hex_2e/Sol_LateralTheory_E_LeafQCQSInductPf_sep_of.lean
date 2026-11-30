-- Prove2me | solution 1 for LateralTheory.E.LeafQCQSInductPf.sep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:05:51.514992+00:00
-- url     : https://prove2.me/submissions/e2d4479d-0fab-4ecd-b616-41f90cbb9e79

import Definitions.hex_3f.hex_b2.Def_Development_EtaleCohomology_EtaleSheaves_LeafObjFPPf
import Definitions.hex_f1.hex_62.Def_Development_EtaleCohomology_EtaleSheaves_LeafQCQSInductPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafDescendFPPf
  LateralTheory.E.LeafObjFPPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafQCQSInductPf
namespace LateralTheory.E.LeafQCQSInductPf
theorem _root_.solution {X Y : Scheme.{0}} (g : Y ⟶ X) [IsOpenImmersion g] [X.IsSeparated] : Y.IsSeparated :=
  ⟨by rw [← terminal.comp_from g]; infer_instance⟩
end LateralTheory.E.LeafQCQSInductPf
