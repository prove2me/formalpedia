-- Prove2me | solution 1 for GlobalTheory.ProperPoints.stdPart_constBdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:29:20.46352+00:00
-- url     : https://prove2.me/submissions/4d978b41-8df4-4111-9bd1-bc8409d40a3b

import Mathlib
import Definitions.hex_d9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsClosedEmbeddingOfAffine
import Definitions.hex_a9.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompactSpacePts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Topology Filter TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Points
open GlobalTheory GlobalTheory.ProperPoints
variable {I F : Type} [NormedField F] (𝒰 : Ultrafilter I)
variable [ProperSpace F]
namespace GlobalTheory.ProperPoints
theorem _root_.solution (a : F) : stdPart 𝒰 F (constBdd 𝒰 F a) = a :=
  choose_eq 𝒰 _ (fun _ => a) rfl tendsto_const_nhds
end GlobalTheory.ProperPoints
