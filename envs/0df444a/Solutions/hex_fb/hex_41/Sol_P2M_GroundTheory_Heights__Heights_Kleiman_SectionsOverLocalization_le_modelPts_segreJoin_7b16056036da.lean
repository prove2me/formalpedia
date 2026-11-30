-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_le_modelPts_segreJoin_7b16056036da
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:55:20.896991+00:00
-- url     : https://prove2.me/submissions/e29565cc-130d-4e48-85cd-a6f6b46053d7

import Mathlib
import Definitions.hex_e9.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreJoin
import Definitions.hex_14.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSegreBase
import Theorems.hex_7f.hex_53.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreChart_adm_0ab180ca58f9
import Theorems.hex_25.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locIn_segre_diag_f25f00aca0b2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2 (joinVec joinChart oneBlock pullDeg locIn modelPts)
open GroundTheory.Heights₂.Heights.NumbersDVR (segreVec)
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type}
  {Ω : Type} [Field Ω] [Algebra S Ω] (y : (Σ k, ι k) → Ω)
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution [DecidableEq K] :
    modelPts S (oneBlock (segreVec y)) ⊆ modelPts S (segreJoin y) := by
  rintro _ ⟨c', hc', p, hp, rfl⟩
  have ec : c' = fun _ : Unit => c' () := funext fun u => by cases u; rfl
  generalize c' () = d at ec
  subst ec
  have hd : segreVec y d ≠ 0 := hc' ()
  exact ⟨segreChart d d, segreChart_adm y hd (ne_zero_of_segreVec y hd),
    p.comap (Subalgebra.inclusion (segre_diag_le_block (S := S) y d hd)), inferInstance,
    locIn_segre_diag y d hd p⟩
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
