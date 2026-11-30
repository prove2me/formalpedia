-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.Lit.span_image_spanA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:57:55.322625+00:00
-- url     : https://prove2.me/submissions/218173d8-1f2c-4859-917e-13cd68975bc8

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_01.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_IndexOffRange
import Definitions.hex_b1.hex_ce.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_FinalP
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_FirstTermSizeBound
import Definitions.hex_08.hex_76.Def_Formalism_SharpRestriction_GrowthBounds_JointsLit
import Theorems.hex_d3.hex_7f.Thm_Formalism_BasicNotions_FBC_toO_spec
import Theorems.hex_fc.hex_04.Thm_Formalism_BasicNotions_LatCmp_embW_val
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Formalism.MainNotions.G
open Formalism.BasicNotions Formalism.MainNotions.G IsDedekindDomain NumberField Formalism.MainNotions.G.LatticeSystems
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.Lit
variable {D : D7}
namespace Formalism.MainNotions.G.Joints.Lit
theorem _root_.solution (c : LatCmp D) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
    [IsFractionRing (D.gat u w hg).O (D.gat u w hg).Kf] (T : Set ((D.fm u).lat 0).V) :
    Submodule.span (D.gat u w hg).O (c.cmp u w hg '' (Submodule.span (𝓞 D.what₂.LL) T : Set ((D.fm u).lat 0).V)) =
      Submodule.span (D.gat u w hg).O (c.cmp u w hg '' T) := by
  refine le_antisymm ?_ (Submodule.span_mono (Set.image_mono Submodule.subset_span))
  rw [Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have e : a • x = (algebraMap (𝓞 D.what₂.LL) D.what₂.LL a) • x := (algebraMap_smul D.what₂.LL a x).symm
    rw [e, c.cmp_smul]
    have e2 : c.embW u w hg (algebraMap (𝓞 D.what₂.LL) D.what₂.LL a) =
        algebraMap (D.gat u w hg).O (D.gat u w hg).Kf
          (FBC.toO (D.plEq w) (c.embW u w hg) (c.embW_val u w hg) a) :=
      (FBC.toO_spec (D.plEq w) (c.embW u w hg) (c.embW_val u w hg) a).symm
    rw [e2, algebraMap_smul]
    exact Submodule.smul_mem _ _ hx
end Formalism.MainNotions.G.Joints.Lit
