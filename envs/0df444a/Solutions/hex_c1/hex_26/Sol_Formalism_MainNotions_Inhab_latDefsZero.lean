-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.latDefsZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:24:43.05182+00:00
-- url     : https://prove2.me/submissions/facc8082-ec04-4fdc-9326-0e92e15d6e27

import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_01.hex_de.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ClassRecordRowDimensionZero
import Definitions.hex_c7.hex_ee.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraKer
import Theorems.hex_e8.hex_76.Thm_Formalism_MainNotions_Inhab_inLoc_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.MainNotions.G NumberField IsDedekindDomain
variable (D : D7) [∀ u j, Subsingleton ((D.fm u).lat j).V]
  (hM : ∀ u w h, (D.gat u w h).M = ⊥)
  (S : ∀ u w (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)),
    haveI : Fact (D.what₂.places.resChar w).Prime := ⟨D.what₂.places.resChar_prime w⟩
    ServedEmb D u w h)
variable {L : SizeData₂ D} (X : Inst D L) (Y : LatInst D) (K : Consts) [∀ u, Subsingleton (D.div.Nu u).V]
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (hV : ∀ u w hg, Y.Vram u w hg = ⊥) : LatDefs D L X Y K (latCmpZero D hM S) where
  vram := fun u w hg => by
    rw [hV u w hg]
    have h1 : Submodule.span (D.gat u w hg).Kf ((latCmpZero D hM S).cmp u w hg '' ((D.fm u).ramSub : Set ((D.fm u).lat 0).V)) = ⊥ :=
      span_zero_image (R := ℕ) _ (fun _ => rfl) _
    rw [h1]
    rfl
  served := fun u w hg _ x => by
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => Submodule.zero_mem _, fun _ => inLoc_zero _ _⟩
  atT := fun u w _ x => by
    rw [Subsingleton.elim x 0, map_zero]
    exact ⟨fun _ => Submodule.zero_mem _, fun _ => inLoc_zero _ _⟩
end Formalism.MainNotions.Inhab
